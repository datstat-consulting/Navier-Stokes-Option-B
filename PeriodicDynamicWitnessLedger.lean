import PeriodicDynamicWitnessedHistoryBridge

open MeasureTheory Set

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
variable {ret : RegeneratedRetest regs basePoint} {N : ℕ} {M radius τ : ℝ}

/-- A dynamic batch records a fresh witnessed event in its next register. -/
theorem FlexibleFloorWorkSplitRegistry.DynamicWitnessedBatch.recorded_event
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    {split : FlexibleFloorWorkSplitRegistry queue} {chart : FloorTaylorChart r s radius}
    {A : ℝ} {hA : 0 ≤ A} {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range N}
    {cells : Finset CellLabel} {hit : Register → CellLabel → ℝ → Prop} {H : ℝ}
    {reason : Register → ℝ → FloorTaylorEvent → Prop} {active next : Register}
    (h : split.DynamicWitnessedBatch ret chart A hA S hS cells hit H reason active next) :
    ∃ closed : Register, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit closed i q ∧ active ⊆ closed ∧
      ∃ x ∈ ret.events, x ∉ closed ∧ x.2 ∈ Ico r q ∧ reason closed q x ∧
        x ∈ next ∧ next = insert x closed := by
  classical
  obtain ⟨tail, _, _, hretained, i, hi, q, hq, hhit, _, _, x, hx, hfresh, htime, hreason, hnext⟩ := h
  let closed := (active :: tail).getLast (by simp)
  refine ⟨closed, i, hi, q, hq, hhit, hretained active (by simp), x, hx, hfresh, htime, hreason, ?_, hnext⟩
  rw [hnext]
  exact Finset.mem_insert_self _ _

/-- Every witnessed dynamic insertion remains in the final hull, with its
    triggering evidence available from the same history. -/
theorem FlexibleFloorWorkSplitRegistry.DynamicWitnessedHistory.records_retained
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    {split : FlexibleFloorWorkSplitRegistry queue} {chart : FloorTaylorChart r s radius}
    {A : ℝ} {hA : 0 ≤ A} {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range N}
    {cells : Finset CellLabel} {hit : Register → CellLabel → ℝ → Prop} {H : ℝ}
    {reason : Register → ℝ → FloorTaylorEvent → Prop} {initial final : Register}
    (h : split.DynamicWitnessedHistory ret chart A hA S hS cells hit H reason initial final) :
    ∃ history : List Register,
      (initial :: history).IsChain (split.DynamicWitnessedBatch ret chart A hA S hS cells hit H reason) ∧
      (∀ stage ∈ initial :: history, stage ⊆ final) ∧
      ∀ active next, next ∈ initial :: history →
        split.DynamicWitnessedBatch ret chart A hA S hS cells hit H reason active next →
        ∃ closed : Register, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit closed i q ∧ active ⊆ closed ∧
          ∃ x ∈ ret.events, x ∉ closed ∧ x.2 ∈ Ico r q ∧ reason closed q x ∧ x ∈ final ∧
            next = insert x closed := by
  obtain ⟨history, hchain, hretained⟩ := h.retains_stages
  refine ⟨history, hchain, hretained, ?_⟩
  intro active next hnext hstep
  obtain ⟨closed, i, hi, q, hq, hhit, hsub, x, hx, hfresh, htime, hreason, hxnext, heq⟩ := hstep.recorded_event
  exact ⟨closed, i, hi, q, hq, hhit, hsub, x, hx, hfresh, htime, hreason, hretained next hnext hxnext, heq⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
