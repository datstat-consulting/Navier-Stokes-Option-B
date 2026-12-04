import PeriodicDynamicReceiverSaturation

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

/-- The finite sequence of dynamic insertions, including the signed
    saturation batches between them and the final signed tail. -/
def FlexibleFloorWorkSplitRegistry.DynamicSignedHistory
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (ret : RegeneratedRetest regs basePoint)
    (chart : FloorTaylorChart r s radius) (A : ℝ) (hA : 0 ≤ A)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ)
    (initial final : Register) : Prop :=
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
      (before :: tail).IsChain signed ∧
      (∀ stage ∈ before :: tail, before ⊆ stage ∧ stage ⊆ all) ∧
      (∀ stage ∈ before :: tail, stage ⊆ (before :: tail).getLast (by simp)) ∧
      final = (before :: tail).getLast (by simp)

set_option maxHeartbeats 5000000 in
/-- Dynamic saturation returns its finite insertion certificate as well
    as the final good receiver crossing. -/
theorem FlexibleFloorWorkSplitRegistry.exists_dynamic_signed_saturation_with_history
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
    ∃ final : Register, initial ⊆ final ∧ final ⊆ ret.events ∪ split.expandedEvents ∧
      split.DynamicSignedHistory ret chart A hA S hS cells hit H initial final ∧
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels ret.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (ret.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
            final part t| ≤ τ) ∧
        (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q) ∧
        good final q := by
  obtain ⟨history, hchain, hvalid, hlen, tail, htailchain, htailvalid, hretained, i, hi, q, hq, hhit, hstable, hgood⟩ :=
    split.exists_dynamic_signed_saturation (ret := ret) chart A hA S hS cells hit H hr hs hH hM hτ
      hfind good hresolve initial hinit
  let before := (initial :: history).getLast (by simp)
  let final := (before :: tail).getLast (by simp)
  have hbefore : initial ⊆ before := (hvalid before (List.getLast_mem (by simp))).1
  have hbeforeFinal : before ⊆ final := hretained before (by simp [before])
  have hfinal : final ⊆ ret.events ∪ split.expandedEvents := (htailvalid final (List.getLast_mem (by simp))).2
  refine ⟨final, hbefore.trans hbeforeFinal, hfinal, ?_, i, hi, q, hq, hhit, hstable.1, hstable.2, hgood⟩
  exact ⟨history, hchain, hvalid, hlen, tail, htailchain, htailvalid, hretained, rfl⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
