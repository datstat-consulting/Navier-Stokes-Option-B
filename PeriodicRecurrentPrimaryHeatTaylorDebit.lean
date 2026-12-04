import PeriodicRecurrentHeatWindowTaylorDebit
import PeriodicRecurrentTaylorDissipationDebit

open MeasureTheory Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 1800000 in
/-- A two-low excess in the primary retest either exceeds the receiver cap
    at reset or uses its own earlier equal-cap heat window. The full signed
    Taylor work is charged to dissipation on that physical window. -/
theorem exists_uniform_primaryHeatWindow_taylorDebit
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) :
    ∃ C > (0 : ℝ),
      ∀ {r s scale B floor charge detector testConstant aboveTestConstant b payment terminal : ℝ}
        {seeds : Finset WaveVector}
        {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
        {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
        {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
        {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {initial active : Register} {i : CellLabel} {q : ℝ},
        0 ≤ r → s < T → (2048 : ℝ) ^ 2 ≤ scale → 8 * heatInputFloor scale ≤ floor → 0 ≤ terminal →
        ret.SignedRetestCertificate S hS initial terminal → ret.FirstCrossing S hS active i q →
        let M := min floor (heatInputFloor scale / 4) / 2
        let test := ret.cellTest active (S active) (hS active) i
        ret.tolerance / 4 < |test.floorLowLowWork hu M r q| →
        ∃ η > (0 : ℝ), (η / 2) ^ 2 < periodicFloorReceiverEnergy M u r ∨
          ∃ t ∈ Ioo r q, periodicFloorReceiverEnergy M u t = η ^ 2 ∧
            (∀ v ∈ Ico r t, periodicFloorReceiverEnergy M u v < η ^ 2) ∧
            hu.HasFloorReceiverHeatPackets M η r t ∧ hu.HasFloorReceiverInputRecord M η r t payment ∧
            let δ := Real.sqrt M * η
            let a := ownershipHeatWindowStart ν 1 δ δ M r t
            r ≤ a ∧ a < t ∧ t - a ≤ (2048 : ℝ) ^ 2 / (ν * scale) ∧
            scale * (ν * |periodicFloorTaylorRunningWork M test.shells ret.taylorCutoff ret.sectionModes
              test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.selector u
                e.taylorChart.center e.taylorChart.cutoff a t|) ≤
              C * Real.sqrt terminal * scale ^ (-(11 / 18 : ℝ)) *
                (dissipationMeasure T ν 0 u (Ioc a t)).toReal := by
  obtain ⟨C, hC, hwork⟩ := exists_uniform_primaryTaylor_dissipationDebit
  refine ⟨C, hC, ?_⟩
  intro r s scale B floor charge detector testConstant aboveTestConstant b payment terminal seeds e regs basePoint
    ret S hS initial active i q hr hs hlarge hfloor hterminal hcert hcross M test hexcess
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hM : 1 ≤ M := one_le_floorReceiver_cutoff_of_large_scale hlarge hfloor
  have hMroot : M = Real.sqrt scale / 2048 := by
    have hheat : 0 ≤ heatInputFloor scale := by unfold heatInputFloor; positivity
    have hcut : heatInputFloor scale / 4 ≤ floor := by linarith only [hheat, hfloor]
    dsimp only [M]
    rw [min_eq_right hcut]
    unfold heatInputFloor
    ring
  have hM52 : M ≤ scale ^ (5 / 9 : ℝ) := by
    rw [hMroot]
    refine (div_le_self (Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 2048)).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le e.scale_ge_one (by norm_num)
  obtain ⟨η, hη, hreset | ⟨t, ht, hhit, hfirst, hheat, hinput⟩⟩ :=
    hcross.receiver_before_twoLow_work (hcert.2.1 hM) hexcess
  · exact ⟨η, hη, Or.inl hreset⟩
  let δ := Real.sqrt M * η
  let a := ownershipHeatWindowStart ν 1 δ δ M r t
  obtain ⟨ha, hat, hlength⟩ := hheat.physical_window (zero_lt_one.trans_le hM) hη
  have hwindow : t - a ≤ (2048 : ℝ) ^ 2 / (ν * scale) := by
    refine hlength.trans_eq ?_
    change 1 / (ν * M ^ 2) = _
    rw [hMroot, div_pow, Real.sq_sqrt hscale.le]
    field_simp [hν.ne', hscale.ne']
  exact ⟨η, hη, Or.inr ⟨t, ht, hhit, hfirst, hheat, hinput, ha, hat, hwindow,
    hwork hν.le hr hs hM hM52 hterminal hcert.1 hcross ha hat.le ht.2.le⟩⟩

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
