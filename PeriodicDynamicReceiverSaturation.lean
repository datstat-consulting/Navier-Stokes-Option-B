import PeriodicAugmentedFloorSaturation
import PeriodicAffineMovingUniversalParent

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

set_option maxHeartbeats 5000000 in
/-- Retest an arbitrary active-set-dependent receiver condition after each
    earlier parent insertion, while retaining the signed chart batches. -/
theorem FlexibleFloorWorkSplitRegistry.exists_dynamic_signed_saturation
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (chart : FloorTaylorChart r s radius)
    (A : ℝ) (hA : 0 ≤ A) (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ)
    (hr : 0 ≤ r) (hs : s < T) (hH : 0 < H) (hM : 0 < M) (hτ : 0 < τ)
    (hfind : ∀ active ⊆ ret.events ∪ split.expandedEvents, ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q)
    (good : Register → ℝ → Prop)
    (hresolve : ∀ active ⊆ ret.events ∪ split.expandedEvents, ∀ q ∈ Ioo r s,
      good active q ∨ ∃ x ∈ ret.events, x ∉ active ∧ x.2 ∈ Ico r q)
    (initial : Register) (hinit : initial ⊆ ret.events ∪ split.expandedEvents) :
    let all := ret.events ∪ split.expandedEvents
    let signed := split.SignedInserts ret chart A hA S hS cells hit H
    let stable (active : Register) (q : ℝ) :=
      (∀ j ∈ periodicTransitionLabels ret.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
        |queue.work chart (ret.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j)
          active part t| ≤ τ) ∧
      ∀ x ∈ active, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H active x q
    let batch (active next : Register) := ∃ tail : List Register,
      let closed := (active :: tail).getLast (by simp)
      (active :: tail).IsChain signed ∧
      (∀ stage ∈ active :: tail, active ⊆ stage ∧ stage ⊆ all) ∧
      (∀ stage ∈ active :: tail, stage ⊆ closed) ∧
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit closed i q ∧ stable closed q ∧
        ∃ x ∈ ret.events, x ∉ closed ∧ x.2 ∈ Ico r q ∧ next = insert x closed
    ∃ history : List Register,
      (initial :: history).IsChain batch ∧
      (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ all) ∧
      history.length ≤ all.card - initial.card ∧
      ∃ tail : List Register,
        let before := (initial :: history).getLast (by simp)
        let final := (before :: tail).getLast (by simp)
        (before :: tail).IsChain signed ∧
        (∀ stage ∈ before :: tail, before ⊆ stage ∧ stage ⊆ all) ∧
        (∀ stage ∈ before :: tail, stage ⊆ final) ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧ stable final q ∧ good final q := by
  classical
  intro all signed stable batch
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
    rcases hresolve closed hclosed q hq with hgood | ⟨x, hx, hfresh, hxq⟩
    · exact Or.inl ⟨tail, hchain, hvalid', hretained, i, hi, q, hq, hhit, hstable, hgood⟩
    · refine Or.inr ⟨insert x closed, ?_, ?_, ?_⟩
      · exact ⟨tail, hchain, hvalid', hretained, i, hi, q, hq, hhit, hstable, x, hx, hfresh, hxq, rfl⟩
      · exact ⟨hvalid.1.trans (hactiveClosed.trans (Finset.subset_insert _ _)),
          Finset.insert_subset (Finset.mem_union_left _ hx) hclosed⟩
      · exact (Finset.card_le_card hactiveClosed).trans_lt (Finset.card_lt_card (Finset.ssubset_insert hfresh))
  obtain ⟨history, hchain, hvalid, hdone, hlength⟩ := exists_finite_saturation_chain Finset.card all.card
    valid done batch (fun _ h => Finset.card_le_card h.2) advance initial ⟨Subset.rfl, hinit⟩
  exact ⟨history, hchain, hvalid, hlength, hdone⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
