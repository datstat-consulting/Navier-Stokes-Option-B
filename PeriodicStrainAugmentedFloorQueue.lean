import PeriodicAugmentedFloorSaturation
import PeriodicStrainFloorQueue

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

set_option maxHeartbeats 4000000 in
/-- Extend an existing strain history through the joint chart and side
    saturation without losing any recorded strain source. -/
theorem StrainRetestHistory.exists_augmentedFloor_extension
    {oldS : Register → Finset ℕ} {oldhS : ∀ active, oldS active ⊆ Finset.range ret.cutoff}
    {initial : Register} {strainHit : ℝ → Prop} {strainSource : ℝ → FloorTaylorEvent → Prop} {terminal : ℝ}
    (hstrain : ret.StrainRetestHistory oldS oldhS initial strainHit strainSource terminal)
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N} (split : FlexibleFloorWorkSplitRegistry queue)
    (chart : FloorTaylorChart r s radius) {L : ℝ} (hL : ret.width ≤ L) (A : ℝ) (hA : 0 ≤ A)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (signedHit : Register → CellLabel → ℝ → Prop) (H : ℝ)
    (hr : 0 ≤ r) (hs : s < T) (hH : 0 < H) (hM : 0 < M) (hτ : 0 < τ)
    (hcross : ∀ active ⊆ ((ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL).events ∪ split.expandedEvents,
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, signedHit active i q) :
    ∃ previous ⊆ ret.events, initial ⊆ previous ∧ StrainRecordsCover r strainHit strainSource previous ∧
      ∃ history : List Register,
        let wide := (ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
        let final := (previous :: history).getLast (by simp)
        (previous :: history).IsChain (split.SignedInserts wide chart A hA S hS cells signedHit H) ∧
        (∀ active ∈ previous :: history, previous ⊆ active ∧ active ⊆ wide.events ∪ split.expandedEvents) ∧
        (∀ active ∈ previous :: history, active ⊆ final) ∧
        history.length ≤ (wide.events ∪ split.expandedEvents).card - previous.card ∧
        StrainRecordsCover r strainHit strainSource final ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, signedHit final i q ∧
          (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
            |queue.work chart (wide.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
              final part t| ≤ τ) ∧
          ∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q := by
  classical
  obtain ⟨oldHistory, _, hvalid, _, hcover, _⟩ := hstrain
  let previous := (initial :: oldHistory).getLast (by simp)
  have hprev := hvalid previous (List.getLast_mem (by simp))
  let wide := (ret.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
  have hprev' : previous ⊆ wide.events ∪ split.expandedEvents :=
    (hprev.2.trans (ret.events_subset_addSourceEvents split.expandedEvents)).trans Finset.subset_union_left
  obtain ⟨history, hchain, hvalid', hretained, hlength, hdone⟩ :=
    split.exists_signed_saturation (ret := wide) chart A hA S hS cells signedHit H hr hs hH hM hτ hcross previous hprev'
  let final := (previous :: history).getLast (by simp)
  have hpreviousFinal : previous ⊆ final := hretained previous (by simp)
  exact ⟨previous, hprev.2, hprev.1, hcover, history, hchain, hvalid', hretained, hlength,
    hcover.mono hpreviousFinal, hdone⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
