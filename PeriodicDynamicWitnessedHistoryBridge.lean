import PeriodicDynamicWitnessedHistory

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

/-- Every witnessed batch enlarges the active register. -/
theorem FlexibleFloorWorkSplitRegistry.DynamicWitnessedBatch.subset_next
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    {split : FlexibleFloorWorkSplitRegistry queue} {chart : FloorTaylorChart r s radius}
    {A : ℝ} {hA : 0 ≤ A} {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range N}
    {cells : Finset CellLabel} {hit : Register → CellLabel → ℝ → Prop} {H : ℝ}
    {reason : Register → ℝ → FloorTaylorEvent → Prop} {active next : Register}
    (h : split.DynamicWitnessedBatch ret chart A hA S hS cells hit H reason active next) : active ⊆ next := by
  classical
  obtain ⟨tail, _, _, hretained, _, _, _, _, _, _, _, x, _, _, _, _, hnext⟩ := h
  rw [hnext]
  exact (hretained active (by simp)).trans (Finset.subset_insert _ _)

private theorem witnessed_chain_subsets_getLast {α : Type*} {l : List (Finset α)}
    (h : l.IsChain (· ⊆ ·)) (hne : l ≠ []) :
    ∀ a ∈ l, a ⊆ l.getLast hne := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp h
      intro a ha
      simp only [List.getLast_cons_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hxy.trans (ih hrest (by simp) y (by simp))
      · exact ih hrest (by simp) a ha

/-- Every register in a witnessed history is retained in the final hull. -/
theorem FlexibleFloorWorkSplitRegistry.DynamicWitnessedHistory.retains_stages
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    {split : FlexibleFloorWorkSplitRegistry queue} {chart : FloorTaylorChart r s radius}
    {A : ℝ} {hA : 0 ≤ A} {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range N}
    {cells : Finset CellLabel} {hit : Register → CellLabel → ℝ → Prop} {H : ℝ}
    {reason : Register → ℝ → FloorTaylorEvent → Prop} {initial final : Register}
    (h : split.DynamicWitnessedHistory ret chart A hA S hS cells hit H reason initial final) :
    ∃ history : List Register,
      (initial :: history).IsChain (split.DynamicWitnessedBatch ret chart A hA S hS cells hit H reason) ∧
      ∀ stage ∈ initial :: history, stage ⊆ final := by
  obtain ⟨history, hchain, _, _, tail, _, _, hretained, hfinal⟩ := h
  let before := (initial :: history).getLast (by simp)
  have hmono : (initial :: history).IsChain (· ⊆ ·) :=
    hchain.imp fun _ _ hstep => hstep.subset_next
  have hbefore : ∀ stage ∈ initial :: history, stage ⊆ before :=
    witnessed_chain_subsets_getLast hmono (by simp)
  have hbeforeFinal : before ⊆ final := by
    rw [hfinal]
    exact hretained before (by simp [before])
  exact ⟨history, hchain, fun stage hstage => (hbefore stage hstage).trans hbeforeFinal⟩

/-- A witnessed history also supplies the original signed-history certificate. -/
theorem FlexibleFloorWorkSplitRegistry.DynamicWitnessedHistory.toSignedHistory
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    {split : FlexibleFloorWorkSplitRegistry queue} {chart : FloorTaylorChart r s radius}
    {A : ℝ} {hA : 0 ≤ A} {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range N}
    {cells : Finset CellLabel} {hit : Register → CellLabel → ℝ → Prop} {H : ℝ}
    {reason : Register → ℝ → FloorTaylorEvent → Prop} {initial final : Register}
    (h : split.DynamicWitnessedHistory ret chart A hA S hS cells hit H reason initial final) :
    split.DynamicSignedHistory ret chart A hA S hS cells hit H initial final := by
  obtain ⟨history, hchain, hvalid, hlength, tail, htail, htailvalid, hretained, hfinal⟩ := h
  refine ⟨history, ?_, hvalid, hlength, tail, htail, htailvalid, hretained, hfinal⟩
  apply hchain.imp
  intro active next hstep
  obtain ⟨tail, htail, hvalid, hretained, i, hi, q, hq, hhit, hwork, hside,
    x, hx, hfresh, hwhen, _, hnext⟩ := hstep
  exact ⟨tail, htail, hvalid, hretained, i, hi, q, hq, hhit, ⟨hwork, hside⟩, x, hx, hfresh, hwhen, hnext⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
