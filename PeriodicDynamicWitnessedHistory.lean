import PeriodicDynamicSaturationHistory

open Filter MeasureTheory Set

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

/-- One dynamic insertion records the witness that caused it, after the
    intervening signed-work insertions have been saturated. -/
def FlexibleFloorWorkSplitRegistry.DynamicWitnessedBatch
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (ret : RegeneratedRetest regs basePoint)
    (chart : FloorTaylorChart r s radius) (A : ℝ) (hA : 0 ≤ A)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ)
    (reason : Register → ℝ → FloorTaylorEvent → Prop) (active next : Register) : Prop :=
  let all := ret.events ∪ split.expandedEvents
  let signed := split.SignedInserts ret chart A hA S hS cells hit H
  ∃ tail : List Register,
    let closed := (active :: tail).getLast (by simp)
    (active :: tail).IsChain signed ∧
    (∀ stage ∈ active :: tail, active ⊆ stage ∧ stage ⊆ all) ∧
    (∀ stage ∈ active :: tail, stage ⊆ closed) ∧
    ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit closed i q ∧
      (∀ j ∈ periodicTransitionLabels ret.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
        |queue.work chart (ret.receiverCellTestAt N split.expandedEvents closed A hA (S closed) (hS closed) j)
          closed part t| ≤ τ) ∧
      (∀ x ∈ closed, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H closed x q) ∧
      ∃ x ∈ ret.events, x ∉ closed ∧ x.2 ∈ Ico r q ∧ reason closed q x ∧ next = insert x closed

/-- A finite saturation history retains a reason for each dynamic insertion. -/
def FlexibleFloorWorkSplitRegistry.DynamicWitnessedHistory
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (ret : RegeneratedRetest regs basePoint)
    (chart : FloorTaylorChart r s radius) (A : ℝ) (hA : 0 ≤ A)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ)
    (reason : Register → ℝ → FloorTaylorEvent → Prop) (initial final : Register) : Prop :=
  let all := ret.events ∪ split.expandedEvents
  let signed := split.SignedInserts ret chart A hA S hS cells hit H
  ∃ history : List Register,
    (initial :: history).IsChain (split.DynamicWitnessedBatch ret chart A hA S hS cells hit H reason) ∧
    (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ all) ∧
    history.length ≤ all.card - initial.card ∧
    ∃ tail : List Register,
      let before := (initial :: history).getLast (by simp)
      (before :: tail).IsChain signed ∧
      (∀ stage ∈ before :: tail, before ⊆ stage ∧ stage ⊆ all) ∧
      (∀ stage ∈ before :: tail, stage ⊆ (before :: tail).getLast (by simp)) ∧
      final = (before :: tail).getLast (by simp)

set_option maxHeartbeats 5000000 in
/-- Saturation preserves witnesses for its dynamic insertions, in addition
    to the signed insertion chain and final receiver condition. -/
theorem FlexibleFloorWorkSplitRegistry.exists_dynamic_signed_saturation_with_witnesses
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (chart : FloorTaylorChart r s radius)
    (A : ℝ) (hA : 0 ≤ A) (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ)
    (hr : 0 ≤ r) (hs : s < T) (hH : 0 < H) (hM : 0 < M) (hτ : 0 < τ)
    (hfind : ∀ active ⊆ ret.events ∪ split.expandedEvents, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q)
    (good : Register → ℝ → Prop) (reason : Register → ℝ → FloorTaylorEvent → Prop)
    (hresolve : ∀ active ⊆ ret.events ∪ split.expandedEvents, ∀ q ∈ Ioo r s,
      good active q ∨ ∃ x ∈ ret.events, x ∉ active ∧ x.2 ∈ Ico r q ∧ reason active q x)
    (initial : Register) (hinit : initial ⊆ ret.events ∪ split.expandedEvents) :
    ∃ final : Register, initial ⊆ final ∧ final ⊆ ret.events ∪ split.expandedEvents ∧
      split.DynamicWitnessedHistory ret chart A hA S hS cells hit H reason initial final ∧
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels ret.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (ret.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        good final q := by
  classical
  let all := ret.events ∪ split.expandedEvents
  let signed := split.SignedInserts ret chart A hA S hS cells hit H
  let batch := split.DynamicWitnessedBatch ret chart A hA S hS cells hit H reason
  let stable (active : Register) (q : ℝ) :=
    (∀ j ∈ periodicTransitionLabels ret.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
      |queue.work chart (ret.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j)
        active part t| ≤ τ) ∧
    ∀ x ∈ active, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H active x q
  let valid (active : Register) := initial ⊆ active ∧ active ⊆ all
  let done (active : Register) := ∃ tail : List Register,
    let final := (active :: tail).getLast (by simp)
    (active :: tail).IsChain signed ∧
    (∀ stage ∈ active :: tail, active ⊆ stage ∧ stage ⊆ all) ∧
    (∀ stage ∈ active :: tail, stage ⊆ final) ∧
    ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧ stable final q ∧ good final q
  have advance (active : Register) (hvalid : valid active) :
      done active ∨ ∃ next, batch active next ∧ valid next ∧ active.card < next.card := by
    obtain ⟨tail, hchain, hvalid', hretained, _, i, hi, q, hq, hhit, hwork, hside⟩ :=
      split.exists_signed_saturation (ret := ret) chart A hA S hS cells hit H hr hs hH hM hτ hfind active hvalid.2
    let closed := (active :: tail).getLast (by simp)
    have hclosed : closed ⊆ all := (hvalid' closed (List.getLast_mem (by simp))).2
    have hactiveClosed : active ⊆ closed := hretained active (by simp)
    have hstable : stable closed q := ⟨hwork, hside⟩
    rcases hresolve closed hclosed q hq with hgood | ⟨x, hx, hfresh, hxq, hreason⟩
    · exact Or.inl ⟨tail, hchain, hvalid', hretained, i, hi, q, hq, hhit, hstable, hgood⟩
    · refine Or.inr ⟨insert x closed, ?_, ?_, ?_⟩
      · exact ⟨tail, hchain, hvalid', hretained, i, hi, q, hq, hhit, hwork, hside, x, hx, hfresh, hxq, hreason, rfl⟩
      · exact ⟨hvalid.1.trans (hactiveClosed.trans (Finset.subset_insert _ _)),
          Finset.insert_subset (Finset.mem_union_left _ hx) hclosed⟩
      · exact (Finset.card_le_card hactiveClosed).trans_lt (Finset.card_lt_card (Finset.ssubset_insert hfresh))
  obtain ⟨history, hchain, hvalid, hdone, hlength⟩ := exists_finite_saturation_chain Finset.card all.card
    valid done batch (fun _ h => Finset.card_le_card h.2) advance initial ⟨Subset.rfl, hinit⟩
  obtain ⟨tail, htailchain, htailvalid, hretained, i, hi, q, hq, hhit, hstable, hgood⟩ := hdone
  let before := (initial :: history).getLast (by simp)
  let final := (before :: tail).getLast (by simp)
  have hbefore : initial ⊆ before := (hvalid before (List.getLast_mem (by simp))).1
  have hbeforeFinal : before ⊆ final := hretained before (by simp [before])
  have hfinal : final ⊆ all := (htailvalid final (List.getLast_mem (by simp))).2
  refine ⟨final, hbefore.trans hbeforeFinal, hfinal, ?_, i, hi, q, hq, hhit, hstable.1, hstable.2, hgood⟩
  exact ⟨history, hchain, hvalid, hlength, tail, htailchain, htailvalid, hretained, rfl⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
