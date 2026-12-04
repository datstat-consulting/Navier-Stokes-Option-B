import PeriodicFlexibleReceiverFloorSaturation

open Filter MeasureTheory Set
open scoped InnerProductSpace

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

/-- A Taylor insertion is made before the current signed crossing. The
    signed crossing is recomputed after every change of the active hull. -/
def FlexibleFloorWorkRegistries.ReceiverSignedInserts
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
    (ret : RegeneratedRetest regs basePoint) (chart : FloorTaylorChart r s radius)
    (A : ℝ) (hA : 0 ≤ A) (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (active next : Register) : Prop :=
  ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q ∧ queue.ReceiverInserts ret chart A hA S hS q active next

/-- Every inserted source occurs strictly before the signed crossing of
    the state that triggered its insertion, or is present at reset. -/
theorem FlexibleFloorWorkRegistries.ReceiverSignedInserts.event_before_hit
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N} {chart : FloorTaylorChart r s radius}
    {A : ℝ} {hA : 0 ≤ A} {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range N}
    {cells : Finset CellLabel} {hit : Register → CellLabel → ℝ → Prop} {active next : Register}
    (h : queue.ReceiverSignedInserts ret chart A hA S hS cells hit active next) :
    ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q ∧ ∃ x ∈ queue.contactEvents,
      x ∉ active ∧ x.2 ∈ Ico r q ∧ next = insert x active := by
  obtain ⟨i, hi, q, hq, hhit, j, hj, part, t, ht, hwork, hfirst, x, hx, hfresh, hne, hcontact, hwhen, hnext⟩ := h
  refine ⟨i, hi, q, hq, hhit, x, hx, hfresh, ?_, hnext⟩
  rcases hwhen with hreset | hprior
  · exact ⟨hreset.ge, by simpa only [hreset] using hq.1⟩
  · exact ⟨hprior.1.le, hprior.2.trans ht.2⟩

private theorem chain_subsets_getLast {α : Type*} {l : List (Finset α)}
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


set_option maxHeartbeats 3500000 in
/-- Saturate Taylor and chart work on the prefix of the current signed
    crossing, recomputing that crossing whenever the hull grows. -/
theorem FlexibleFloorWorkRegistries.exists_receiver_signed_saturation
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N) (chart : FloorTaylorChart r s radius)
    (A : ℝ) (hA : 0 ≤ A) (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop)
    (hcross : ∀ active ⊆ ret.events ∪ queue.contactEvents,
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q)
    (initial : Register) (hinit : initial ⊆ ret.events ∪ queue.contactEvents) (hτ : 0 < τ) :
    ∃ history : List Register,
      let final := (initial :: history).getLast (by simp)
      (initial :: history).IsChain (queue.ReceiverSignedInserts ret chart A hA S hS cells hit) ∧
      (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ ret.events ∪ queue.contactEvents) ∧
      (∀ active ∈ initial :: history, active ⊆ final) ∧
      history.length ≤ (ret.events ∪ queue.contactEvents).card - initial.card ∧
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        ∀ j ∈ periodicTransitionLabels ret.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (ret.receiverCellTestAt N queue.contactEvents final A hA (S final) (hS final) j)
            final part t| ≤ τ := by
  classical
  let all := ret.events ∪ queue.contactEvents
  let valid (active : Register) := initial ⊆ active ∧ active ⊆ all
  let done (active : Register) := ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q ∧
    ∀ j ∈ periodicTransitionLabels ret.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
      |queue.work chart (ret.receiverCellTestAt N queue.contactEvents active A hA (S active) (hS active) j)
        active part t| ≤ τ
  let step := queue.ReceiverSignedInserts ret chart A hA S hS cells hit
  have advance (active : Register) (ha : valid active) :
      done active ∨ ∃ next, step active next ∧ valid next ∧ active.card < next.card := by
    obtain ⟨i, hi, q, hq, hhit⟩ := hcross active ha.2
    by_cases hwithin : ∀ j ∈ periodicTransitionLabels ret.width N,
        ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (ret.receiverCellTestAt N queue.contactEvents active A hA (S active) (hS active) j)
            active part t| ≤ τ
    · exact Or.inl ⟨i, hi, q, hq, hhit, hwithin⟩
    · push Not at hwithin
      obtain ⟨j, hj, part, t, ht, hbad⟩ := hwithin
      obtain ⟨history, hchain, hvalid, _, _, hdone⟩ :=
        queue.exists_receiver_saturation (ret := ret) chart A hA S hS active ha.2 ⟨hq.1, hq.2.le⟩ hτ
      cases history with
      | nil =>
        have hzero := hdone j hj part t ht
        exact (not_le_of_gt hbad hzero).elim
      | cons next rest =>
        have hstep := (List.isChain_cons_cons.mp hchain).1
        have hstep' := hstep
        obtain ⟨_, _, _, _, _, _, _, x, hx, hfresh, _, _, _, hnext⟩ := hstep' 
        have hvalidNext := hvalid next (by simp)
        refine Or.inr ⟨next, ⟨i, hi, q, hq, hhit, hstep⟩, ?_, ?_⟩
        · refine ⟨ha.1.trans hvalidNext.1, ?_⟩
          rw [hnext]
          exact Finset.insert_subset (Finset.mem_union_right _ hx) ha.2
        · rw [hnext]
          exact Finset.card_lt_card (Finset.ssubset_insert hfresh)
  obtain ⟨history, hchain, hvalid, hdone, hlength⟩ := exists_finite_saturation_chain Finset.card all.card
    valid done step (fun _ h => Finset.card_le_card h.2) advance initial ⟨Subset.rfl, hinit⟩
  have hmono : (initial :: history).IsChain (· ⊆ ·) := by
    apply hchain.imp
    intro active next hstep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, x, _, _, _, _, _, hnext⟩ := hstep
    rw [hnext]
    exact Finset.subset_insert _ _
  have hretained := chain_subsets_getLast hmono (by simp)
  exact ⟨history, hchain, hvalid, hretained, hlength, hdone⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
