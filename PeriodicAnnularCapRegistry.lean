import PeriodicAnnularSampledInputPower
import PeriodicAffineLocalClusterFirstHit
import PeriodicReceiverSourceExpansion

open Set

namespace NavierStokes
namespace RecurrentBlockBandExit.RegeneratedRetest

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- On a fixed regular block, a violation of the annular energy cap
    gives a strict first hit in the preassigned sampled input registry.
    Activating that same event traces every incident band of the annulus. -/
theorem exists_annular_cap_or_earlier_sampled_addSourceEvents
    {T ν reset s root B floor charge detector testConstant aboveTestConstant ledger payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    {original : RecurrentBlockBandExit hu reset s root B floor charge detector testConstant aboveTestConstant seeds}
    {regs : original.RegeneratedInputRegistries ledger payment} {basePoint : Space}
    (ret : RegeneratedRetest regs basePoint) (hr : reset ∈ Ico 0 T)
    {horizon lo hi cap : ℝ} (hHorizon : horizon < T) (hLo : 0 < lo) (hHi : lo ≤ hi) (hCap : 0 < cap) :
    ∃ Λ ≥ (1 : ℝ), ∀ {scale : ℝ}, Λ ≤ scale → heatInputFloor root ≤ lo * scale →
      ∀ (O : Finset WaveVector),
        (∀ n ∈ O, 4 * (lo * scale) ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * (hi * scale)) →
      ∃ H : Finset (PeriodicDiscretePhase periodicDyadicGridSize), ∃ events : Finset FloorTaylorEvent,
        let P := periodicConvectionGridOwnershipInputs H
        let level := (lo * cap) ^ 2 * scale
        (∀ z ∈ H, periodicDyadicScale z.1 ≤ 4 * hi * scale) ∧
        O ⊆ ownershipInputClusterModes P ∧
        ∀ {q : ℝ}, q < horizon →
          (∀ t ∈ Icc reset q, scale * ∑ n ∈ O, velocityModeEnergy (fun x => u (x, t)) n ≤ cap ^ 2) ∨
          ∃ t ∈ Ioo reset q, let x : FloorTaylorEvent := (P, t)
            AffineStrictParentAtLevel hu reset q level x ∧
            HeatInputVelocityParent u reset t (4 * hi * scale) level P ∧
            x ∈ (ret.addSourceEvents events).admittedHeatEvents ∧
            ∀ active : Finset FloorTaylorEvent, x ∈ active → ∀ n ∈ O, ∀ k : ℤ,
              n ∈ periodicDyadicBandModes k →
                k ∈ (ret.addSourceEvents events).shells ∧ Sum.inr x ∈ (ret.addSourceEvents events).hull active k := by
  classical
  have hHiPos := hLo.trans_le hHi
  let κ := (lo * cap) ^ 2
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  let resetEnergy := cellIntegral 0 (gradientSquared (fun x => u (x, reset)))
  let Λ := max 1 (max ((resetEnergy + 1) / κ) (1 / (4 * hi)))
  obtain ⟨G₀, hG₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.continuousOn_physicalPeriodicSource hHorizon)
  let G := max 1 G₀
  have hG : 0 < G := zero_lt_one.trans_le (le_max_left _ _)
  have hGradient (t : ℝ) (ht : t ∈ Icc 0 horizon) :
      cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ G := by
    have ht' : physicalTime 1 0 t ∈ Ico 0 T := by
      rw [show physicalTime 1 0 t = t from by simp [physicalTime]]
      exact ⟨ht.1, ht.2.trans_lt hHorizon⟩
    have h := hG₀ t ht
    rw [normalizedFourierSourceAt, dif_pos ht', norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, show physicalTime 1 0 t = t from by simp [physicalTime]] at h
    exact h.trans (le_max_right _ _)
  refine ⟨Λ, le_max_left _ _, ?_⟩
  intro scale hScale hFloor O hO
  have hscale : 0 < scale := zero_lt_one.trans_le ((le_max_left _ _).trans hScale)
  have hR : 1 ≤ 4 * hi * scale := by
    have h : 1 / (4 * hi) ≤ scale := (le_max_right _ _).trans ((le_max_right _ _).trans hScale)
    exact ((div_le_iff₀ (by positivity : 0 < 4 * hi)).mp h).trans_eq (mul_comm _ _)
  let level := κ * scale
  have hLevel : 0 < level := mul_pos hκ hscale
  have hResetEnergy : resetEnergy < level := by
    have h := (div_le_iff₀ hκ).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hScale))
    dsimp only [level]
    linarith only [h]
  have hO₀ : (0 : WaveVector) ∉ O := by
    intro h
    have hLower := (hO 0 h).1
    rw [show frequencyMagnitude 0 = 0 from by simp [frequencyMagnitude, waveLengthSq]] at hLower
    exact (not_le_of_gt (by positivity : 0 < 4 * (lo * scale))) hLower
  let ε := Real.sqrt (level / (2 * G))
  have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hLevel (by positivity))
  have hRemainder : 2 * ε ^ 2 * G = level := by
    dsimp only [ε]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hG.ne']
  obtain ⟨H, hBands, hCover, hPower⟩ := hu.exists_annular_sampledInputPower_lower O hO₀ hε
  let P := periodicConvectionGridOwnershipInputs H
  have hShell (z : PeriodicDiscretePhase periodicDyadicGridSize) (hz : z ∈ H) :
      periodicDyadicScale z.1 ≤ 4 * hi * scale := by
    obtain ⟨m, hm, hb⟩ := hBands z hz
    exact (mem_periodicDyadicBandModes.mp hb).1.le.trans ((hO m hm).2.trans_eq (mul_assoc _ _ _).symm)
  have hAnnular (n : WaveVector) (hn : n ∈ ownershipInputClusterModes P) :
      (16 * (lo * scale)) / 16 ≤ frequencyMagnitude n ∧
        frequencyMagnitude n ≤ 4 * (4 * hi * scale) := by
    obtain ⟨z, hz, hzn⟩ := periodicConvectionGridOwnershipInputs_modes hn
    obtain ⟨m, hm, hzm⟩ := hBands z hz
    refine ⟨?_, (mem_periodicDyadicBandModes.mp hzn).2.le.trans (mul_le_mul_of_nonneg_left (hShell z hz) (by norm_num))⟩
    linarith only [(hO m hm).1, (mem_periodicDyadicBandModes.mp hzn).1, (mem_periodicDyadicBandModes.mp hzm).2]
  have hFloor' : heatInputFloor root ≤ (16 * (lo * scale)) / 16 := by
    linarith only [hFloor]
  obtain ⟨events, _, _, hFind⟩ := hu.exists_preassigned_localAnnular_strictParentRegistry
    (floor := heatInputFloor root) hr.1 hHorizon hLevel P
  refine ⟨H, events, hShell, hCover, ?_⟩
  intro q hq
  by_cases hGood : ∀ t ∈ Icc reset q, scale * ∑ n ∈ O, velocityModeEnergy (fun x => u (x, t)) n ≤ cap ^ 2
  · exact Or.inl hGood
  push Not at hGood
  obtain ⟨w, hw, hBad⟩ := hGood
  let v := fun x => u (x, w)
  have hwH : w < horizon := hw.2.trans_lt hq
  have hwT : w ∈ Ico 0 T := ⟨hr.1.trans hw.1, hwH.trans hHorizon⟩
  have hReset : hu.ownershipInputClusterPower P reset < level :=
    (hu.ownershipInputClusterPower_le_gradientSquared hr P 0).trans_lt hResetEnergy
  have hLarge : 16 * level < ∑ n ∈ O, frequencyMagnitude n ^ 2 * velocityModeEnergy v n := by
    calc
      _ = (4 * (lo * scale)) ^ 2 * (cap ^ 2 / scale) := by
        dsimp only [level, κ]
        field_simp [hscale.ne']
        ring
      _ < (4 * (lo * scale)) ^ 2 * (∑ n ∈ O, velocityModeEnergy v n) :=
        mul_lt_mul_of_pos_left ((div_lt_iff₀ hscale).mpr (by simpa only [v, mul_comm] using hBad)) (by positivity)
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (hO n hn).1 2) (velocityModeEnergy_nonneg _ _)
  have hErr : 2 * ε ^ 2 * cellIntegral 0 (gradientSquared v) ≤ level := by
    rw [← hRemainder]
    exact mul_le_mul_of_nonneg_left (hGradient w ⟨hwT.1, hwH.le⟩) (by positivity)
  have hP := hPower w hwT
  have hActivity : level < hu.ownershipInputClusterPower P w := by
    change 16 * level < ∑ n ∈ O, frequencyMagnitude n ^ 2 * velocityModeEnergy v n at hLarge
    linarith only [hLarge, hP, hErr, hLevel]
  have hRW : reset < w := lt_of_le_of_ne hw.1 (fun h => by
    rw [← h] at hActivity
    exact hReset.not_ge hActivity.le)
  obtain ⟨t, ht, hEvent, hParent, hTest⟩ := hFind le_rfl ⟨hRW, hwH⟩ hR hFloor' P Finset.Subset.rfl
    hReset hActivity.le hAnnular
  let x : FloorTaylorEvent := (P, t)
  have htq : t < q := (lt_of_le_of_ne ht.2 (fun h => by
    have hHit := hParent.2.2.2.1
    change hu.ownershipInputClusterPower P t = level at hHit
    rw [h] at hHit
    exact hActivity.ne hHit.symm)).trans_le hw.2
  have hAdmit : x ∈ (ret.addSourceEvents events).admittedHeatEvents := by
    rcases ret.addSourceEvents_admitted_or_below events hEvent with h | ⟨n, hn, hBelow⟩
    · exact h
    · exact (hBelow.not_ge (hFloor'.trans (hAnnular n hn).1)).elim
  refine Or.inr ⟨t, ⟨ht.1, htq⟩, ⟨hParent.1, ⟨ht.1, htq⟩, hParent.2.2⟩, hTest, hAdmit, ?_⟩
  intro active hactive n hn k hk
  obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp (hCover hn)
  exact (ret.addSourceEvents events).heatEvent_band_has_trace hAdmit hactive hj hnj
    (by intro h; exact periodicDyadicBandModes_zero_notMem k (h ▸ hk)) hk

#print axioms exists_annular_cap_or_earlier_sampled_addSourceEvents

end RecurrentBlockBandExit.RegeneratedRetest
end NavierStokes
