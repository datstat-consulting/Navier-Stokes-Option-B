import PeriodicReceiverSignedFloorSaturation
import PeriodicReceiverSourceExpansion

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

theorem StrainRecordsCover.mono {hit : ℝ → Prop} {source : ℝ → FloorTaylorEvent → Prop}
    {active active' : Register} (h : StrainRecordsCover r hit source active) (hsub : active ⊆ active') :
    StrainRecordsCover r hit source active' := by
  intro t ht
  obtain ⟨record, hrecord, htime, hsource⟩ := h t ht
  exact ⟨record, hsub hrecord, htime, hsource⟩

set_option maxHeartbeats 3500000 in
/-- Continue an existing strain retest with the changing-mask Taylor queue.
    Every previously covered strain hit keeps its same source record. -/
theorem StrainRetestHistory.exists_signedFloor_extension
    {oldS : Register → Finset ℕ} {oldhS : ∀ active, oldS active ⊆ Finset.range ret.cutoff}
    {initial : Register} {strainHit : ℝ → Prop} {strainSource : ℝ → FloorTaylorEvent → Prop} {terminal : ℝ}
    (hstrain : ret.StrainRetestHistory oldS oldhS initial strainHit strainSource terminal)
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N) (chart : FloorTaylorChart r s radius)
    {L : ℝ} (hL : ret.width ≤ L) (A : ℝ) (hA : 0 ≤ A)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (signedHit : Register → CellLabel → ℝ → Prop)
    (hcross : ∀ active ⊆ ((ret.addSourceEvents queue.contactEvents).widenReceiverTraces L hL).events ∪ queue.contactEvents,
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, signedHit active i q) (hτ : 0 < τ) :
    ∃ previous ⊆ ret.events, initial ⊆ previous ∧ StrainRecordsCover r strainHit strainSource previous ∧
      ∃ history : List Register,
        let wide := (ret.addSourceEvents queue.contactEvents).widenReceiverTraces L hL
        let final := (previous :: history).getLast (by simp)
        (previous :: history).IsChain (queue.ReceiverSignedInserts wide chart A hA S hS cells signedHit) ∧
        (∀ active ∈ previous :: history, previous ⊆ active ∧ active ⊆ wide.events ∪ queue.contactEvents) ∧
        (∀ active ∈ previous :: history, active ⊆ final) ∧
        history.length ≤ (wide.events ∪ queue.contactEvents).card - previous.card ∧
        StrainRecordsCover r strainHit strainSource final ∧
        ∃ i ∈ cells, ∃ q ∈ Ioo r s, signedHit final i q ∧
          ∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
            |queue.work chart (wide.receiverCellTestAt N queue.contactEvents final A hA (S final) (hS final) j)
              final part t| ≤ τ := by
  classical
  obtain ⟨oldHistory, _, hvalid, _, hcover, _⟩ := hstrain
  let previous := (initial :: oldHistory).getLast (by simp)
  have hprev := hvalid previous (List.getLast_mem (by simp))
  let wide := (ret.addSourceEvents queue.contactEvents).widenReceiverTraces L hL
  have hprev' : previous ⊆ wide.events ∪ queue.contactEvents :=
    (hprev.2.trans (ret.events_subset_addSourceEvents queue.contactEvents)).trans Finset.subset_union_left
  obtain ⟨history, hchain, hvalid', hretained, hlength, hdone⟩ :=
    queue.exists_receiver_signed_saturation (ret := wide) chart A hA S hS cells signedHit hcross previous hprev' hτ
  let final := (previous :: history).getLast (by simp)
  have hpreviousFinal : previous ⊆ final := hretained previous (by simp)
  exact ⟨previous, hprev.2, hprev.1, hcover, history, hchain, hvalid', hretained, hlength,
    hcover.mono hpreviousFinal, hdone⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
