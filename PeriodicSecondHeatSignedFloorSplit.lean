import PeriodicSignedFloorInputSplit

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 3500000 in
/-- The fixed side registry resolves every signed Taylor insertion at the
    recurrent floor, while the corresponding second-heat field has its
    uniform affine and Taylor bounds. -/
theorem SolvesOn.exists_secondHeat_signedFloorSplit
    {T ν r coreRadius ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : r ∈ Ico 0 T) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RecurrentBlockBandExit.RegeneratedRetest regs basePoint) {N : ℕ} {radius τ : ℝ}
      (queue : RecurrentBlockBandExit.RegeneratedRetest.FlexibleFloorWorkRegistries
        hu r s (4 * RecurrentBlockBandExit.heatInputFloor scale) radius τ N),
      s < T → Λ ≤ scale →
      LowFrequencyTaylorBounds u T (4 * RecurrentBlockBandExit.heatInputFloor scale) scale coreRadius ε ∧
      ∃ split : RecurrentBlockBandExit.RegeneratedRetest.FlexibleFloorWorkSplitRegistry queue,
      ∀ {chart : FloorTaylorChart r s radius} {A : ℝ} {hA : 0 ≤ A}
        {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range N}
        {cells : Finset CellLabel} {hit : Register → CellLabel → ℝ → Prop} {active next : Register},
      queue.ReceiverSignedInserts ret chart A hA S hS cells hit active next →
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q ∧ ∃ x ∈ queue.contactEvents,
        x ∉ active ∧ x.2 ∈ Ico r q ∧ next = insert x active ∧
        ∃ P ⊆ x.1, P.Nonempty ∧ ∃ v ∈ Ico r q, (P, v) ∈ split.contactEvents ∧
          (v = r ∨ v ∈ Ioo r x.2) ∧
          (v = r ∨ hu.ownershipInputClusterPower P v = queue.splitLevel ∧
            ∀ z ∈ Ico r v, hu.ownershipInputClusterPower P z < queue.splitLevel) ∧
          (((0 : WaveVector) ∉ ownershipInputClusterModes P ∧
            HeatInputVelocityParent u r v (RecurrentBlockBandExit.heatInputFloor scale) queue.splitLevel P ∧
            HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity
              (4 * RecurrentBlockBandExit.heatInputFloor scale) (fun y => u (y, z.2)) z.1)
              r v (RecurrentBlockBandExit.heatInputFloor scale) queue.splitLevel P) ∨
          (∀ n ∈ ownershipInputClusterModes P, RecurrentBlockBandExit.heatInputFloor scale ≤ frequencyMagnitude n) ∧
            HeatInputVelocityParent u r v (4 * RecurrentBlockBandExit.heatInputFloor scale) queue.splitLevel P) := by
  obtain ⟨Λ, hΛ, hTaylor⟩ := hu.exists_secondHeat_lowFrequencyTaylorBounds hν hr (radius := coreRadius) hε
  refine ⟨Λ, hΛ, ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs basePoint ret N radius τ queue hs hscale
  have hH : 0 < RecurrentBlockBandExit.heatInputFloor scale := by
    have hscale₀ : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    positivity
  obtain ⟨split⟩ := queue.exists_splitRegistry hr.1 hs
  refine ⟨hTaylor scale hscale, split, ?_⟩
  intro chart A hA S hS cells hit active next hstep
  exact split.resolve_signedInsertion hr.1 hs hH (by positivity) hstep

end NavierStokes
