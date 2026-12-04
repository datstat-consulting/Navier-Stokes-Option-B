import PeriodicAugmentedTerminalFloorQueue
import PeriodicFlexibleReceiverFloorDecay

open MeasureTheory Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 4300000 in
/-- At the reset floor, the actual padded signed queue gives a
    first crossing whose work recombines into high input, transport,
    marked low work, and a controlled physical debit. -/
theorem exists_staticResetFloor_signed_retest_with_marked_debit :
    ∃ C > (0 : ℝ), ∀ {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment terminal τ : ℝ}
      {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint),
    0 < ν → SmoothPeriodicSolenoidal u₀ → spatialMean u₀ = 0 →
    0 ≤ r → s < T → 0 < terminal → 0 < τ →
    terminal ≤ scale * (∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n) →
    scale * highVelocityEnergy (fun x => u (x, r)) (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8 →
    ∀ m : ℕ, 0 < m → ∀ (chart : FloorTaylorChart r s scale⁻¹),
    let M := min floor (heatInputFloor scale / 4) / 2
    1 ≤ M →
    ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ), ∃ N : ℕ,
      ∃ queue : FlexibleFloorWorkRegistries hu r s M scale⁻¹ τ N,
      ∃ split : FlexibleFloorWorkSplitRegistry queue,
        let wide := (ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
        ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        let cells := periodicTransitionLabels L N₀
        let test (active : Register) (i : CellLabel) :=
          wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) i
        let run (active : Register) := (wide.receiverSignedStage split.expandedEvents active A hA N
          (S active) (hS active)).run (wide.zero_notMem_receiverSignedSection N) u r L
        ∀ initial ⊆ ret.events, ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
          (∀ i, terminal / 4 ≤ scale * (test final i).maskEnergy u s) ∧
          ∃ i ∈ cells, ∃ q ∈ Ioo r s,
            |run final i q| = σ ∧
              (∀ j ∈ cells, ∀ t ∈ Ico r q, |run final j t| < σ) ∧
              (∀ t ∈ Icc r q, ∀ j, (test final j).maskEnergy u t ≤ (3 * terminal / 16) / scale) ∧
              (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
                |queue.work chart (test final j) final part t| ≤ τ) ∧
              (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q →
                split.SideResolved (heatInputFloor scale) final x q) ∧
              ∀ j ∈ periodicTransitionLabels L N,
                let G := test final j
                let remaining := G.highInputWork hu M r q + G.floorTransportResidualWork M u r q +
                  if G.second then 0 else G.floorLowLowMarkedWork hu M queue.chart.packets
                    (floorTaylorQueueMarks final) r q
                ν * |run final j q - remaining| ≤
                  3 * ν * τ + C * Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ)) *
                    (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
  classical
  obtain ⟨C, hC, hdebit⟩ := exists_flexibleReceiver_floorLowLow_debit_bound
  refine ⟨C, hC, ?_⟩
  intro T ν r s scale B floor charge detector testConstant aboveTestConstant b payment terminal τ
    u₀ u p hu seeds e regs basePoint ret hν hu₀ hmean hr hs hterminal hτ hseed hreset m hm chart M hM
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hsqrt : Real.sqrt scale ≤ scale ^ (5 / 9 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le e.scale_ge_one (by norm_num)
  have hbound : heatInputFloor scale / 4 / 2 ≤ Real.sqrt scale := by
    unfold heatInputFloor
    linarith only [Real.sqrt_nonneg scale]
  have hMscale : M ≤ scale ^ (5 / 9 : ℝ) :=
    ((div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans hbound).trans hsqrt
  obtain ⟨L, hL, N₀, σ, hσ, hstage⟩ :=
    ret.exists_augmentedTerminal_floorQueue hν hu₀ hmean hr hs hterminal hseed hreset m hm
  obtain ⟨N, _, _, _, queue, split, A, hA, S, hS, hKD, _, hsaturate⟩ :=
    hstage (M := M) (zero_lt_one.trans_le hM) hτ
  let wide := (ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
  refine ⟨L, hL, N₀, σ, hσ, N, queue, split, A, hA, S, hS, ?_⟩
  intro cells test run initial hinit
  obtain ⟨history, _, hvalid, _, _, hterminalRetained, i, hi, q, hq, hhit, hwork, hside⟩ :=
    hsaturate chart initial hinit
  let final := (initial :: history).getLast (by simp)
  have hfinal := hvalid final (List.getLast_mem (by simp))
  refine ⟨final, hfinal.1, hfinal.2, hterminalRetained, i, hi, q, hq, hhit.1, hhit.2.1, hhit.2.2, hwork, hside, ?_⟩
  intro j hj G remaining
  have henergy (t : ℝ) (ht : t ∈ Icc r q) : G.maskEnergy u t ≤ terminal / scale :=
    (hhit.2.2 t ht j).trans (div_le_div_of_nonneg_right (by linarith only [hterminal]) hscale.le)
  have hcost := hdebit wide N queue chart G final hν hr hs hterminal hM hMscale ⟨hq.1, hq.2.le⟩
    (fun part => hwork j hj part q ⟨hq.1.le, le_rfl⟩) hKD henergy
  have hrun : run final j q = G.runningWork u r q :=
    (wide.receiverCellTestAt_runningWork N split.expandedEvents final A hA (S final) (hS final) j q).symm
  have hsplit : G.runningWork u r q = G.highInputWork hu M r q + G.floorTransportResidualWork M u r q +
      (if G.second then 0 else G.floorLowLowWork hu M r q) :=
    hu.retainedTransitionWork_eq_high_add_floor_terms hr hq.1.le (hq.2.trans hs)
      (fun _ hk => wide.shell_scale_ge hk) G
  rw [hrun, hsplit]
  cases hsecond : G.second
  · have heq : G.highInputWork hu M r q + G.floorTransportResidualWork M u r q + G.floorLowLowWork hu M r q -
        remaining = G.floorLowLowWork hu M r q -
          G.floorLowLowMarkedWork hu M queue.chart.packets (floorTaylorQueueMarks final) r q := by
      simp only [remaining, hsecond, Bool.false_eq_true, if_false]
      ring
    simp only [Bool.false_eq_true, if_false]
    rw [heq]
    exact hcost
  · have heq : G.highInputWork hu M r q + G.floorTransportResidualWork M u r q - remaining = 0 := by
      simp only [remaining, hsecond, if_true, add_zero, sub_self]
    simp only [if_true, add_zero, heq, abs_zero, mul_zero]
    positivity

#print axioms exists_staticResetFloor_signed_retest_with_marked_debit

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
