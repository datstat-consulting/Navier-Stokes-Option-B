import PeriodicRecurrentStaticMarkedRetest

open MeasureTheory Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}

set_option maxHeartbeats 2300000 in
/-- The above-floor and transport first-hit registries apply to the actual
    widened signed cell and its selected endpoint. Their charge remains
    after debiting the marked source and the chart error on that prefix. -/
theorem exists_staticReceiverSourceRegistry (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hr : 0 ≤ r) (hs : s < T) (N : ℕ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let M := min floor (heatInputFloor scale / 4) / 2
    ∃ high : RetainedAboveFloorRegistry hu r s M α N,
      ∃ transport : RetainedFloorTransportRegistry hu r s β N,
        ∀ (extra active : Register) {A : ℝ} (hA : 0 ≤ A) (S : Finset ℕ) (hS : S ⊆ Finset.range N)
          (i : CellLabel) (J : Finset OwnershipSpatialSourceIndex)
          {q σ chartDebit markedDebit : ℝ},
          let G := ret.receiverCellTestAt N extra active A hA S hS i
          let run := (ret.receiverSignedStage extra active A hA N S hS).run
            (ret.zero_notMem_receiverSignedSection N) u r ret.width
          let H := G.highInputWork hu M r q
          let R := G.floorTransportResidualWork M u r q
          let marked := G.floorLowLowMarkedWork hu M J (floorTaylorQueueMarks active) r q
          q ∈ Ioo r s → |run i q| = σ →
          ν * |run i q - (H + R + if G.second then 0 else marked)| ≤ chartDebit →
          scale * (ν * |marked|) ≤ markedDebit →
          scale * (chartDebit + ν * (α + β)) + markedDebit < scale * (ν * σ) →
          G.AboveFloorCrossing hu M r q α high.bound high.frontier high.input_gap high.packets high.records ∨
            G.FloorTransportCrossing hu M r q β transport.bound transport.gap transport.frontier
              transport.packets transport.records := by
  intro M
  have hrs := e.time_mem.1.trans e.time_mem.2
  obtain ⟨_, _, hhigh⟩ := hu.exists_retainedTransition_aboveFloor_registry hν.le
  obtain ⟨high, _⟩ := hhigh (M := M) hr hrs hs hα N
  obtain ⟨transport⟩ := hu.exists_retainedFloorTransportRegistry hν.le hr hrs hs hβ N
  refine ⟨high, transport, ?_⟩
  intro extra active A hA S hS i J q σ chartDebit markedDebit G run H R marked hq hhit hchart hmarked hbudget
  have hscale : 0 ≤ scale := zero_le_one.trans e.scale_ge_one
  have hKM (k : ℤ) (hk : k ∈ ret.shells) : M ≤ periodicDyadicScale k := ret.shell_scale_ge hk
  have hq' : q ∈ Ioc r s := ⟨hq.1, hq.2.le⟩
  by_cases hHi : α < |H|
  · exact Or.inl (high.first_crossing G hq' hHi)
  by_cases hTr : β < |R|
  · exact Or.inr (transport.first_crossing G hKM hq' hTr)
  let W := if G.second then 0 else marked
  have hW : |W| ≤ |marked| := by
    dsimp only [W]
    split
    · rw [abs_zero]
      exact abs_nonneg _
    · exact le_rfl
  have hsum : σ ≤ |run i q - (H + R + W)| + |H| + |R| + |marked| := calc
    _ = |(run i q - (H + R + W)) + (H + R + W)| := by rw [sub_add_cancel, hhit]
    _ ≤ |run i q - (H + R + W)| + |H + R + W| := abs_add_le _ _
    _ ≤ |run i q - (H + R + W)| + |H| + |R| + |marked| := by
      have h := (abs_add_le (H + R) W).trans (add_le_add (abs_add_le H R) hW)
      linarith only [h]
  have hcharge : ν * σ ≤ chartDebit + ν * (α + β) + ν * |marked| := by
    have hscaled := mul_le_mul_of_nonneg_left hsum hν.le
    have hHb := mul_le_mul_of_nonneg_left (le_of_not_gt hHi) hν.le
    have hTb := mul_le_mul_of_nonneg_left (le_of_not_gt hTr) hν.le
    dsimp only [W] at hscaled
    linarith only [hscaled, hHb, hTb, hchart]
  have hcontra := mul_le_mul_of_nonneg_left hcharge hscale
  exact False.elim (hbudget.not_ge (by linarith only [hcontra, hmarked]))

#print axioms exists_staticReceiverSourceRegistry

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
