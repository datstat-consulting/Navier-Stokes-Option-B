import PeriodicFloorWorkInputSplit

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

set_option maxHeartbeats 3500000 in
/-- A signed Taylor insertion has a preassigned, strictly earlier side
    source (or reset source), with a physical velocity test on that side. -/
theorem FlexibleFloorWorkSplitRegistry.resolve_signedInsertion
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (hr : 0 ≤ r) (hs : s < T)
    {H : ℝ} (hH : 0 < H) (hM : 0 < M) {chart : FloorTaylorChart r s radius}
    {A : ℝ} {hA : 0 ≤ A} {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range N}
    {cells : Finset CellLabel} {hit : Register → CellLabel → ℝ → Prop} {active next : Register}
    (h : queue.ReceiverSignedInserts ret chart A hA S hS cells hit active next) :
    ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q ∧ ∃ x ∈ queue.contactEvents,
      x ∉ active ∧ x.2 ∈ Ico r q ∧ next = insert x active ∧
      ∃ P ⊆ x.1, P.Nonempty ∧ ∃ v ∈ Ico r q, (P, v) ∈ split.contactEvents ∧
        (v = r ∨ v ∈ Ioo r x.2) ∧
        (v = r ∨ hu.ownershipInputClusterPower P v = queue.splitLevel ∧
          ∀ z ∈ Ico r v, hu.ownershipInputClusterPower P z < queue.splitLevel) ∧
        (((0 : WaveVector) ∉ ownershipInputClusterModes P ∧
          HeatInputVelocityParent u r v H queue.splitLevel P ∧
          HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (4 * H) (fun y => u (y, z.2)) z.1)
            r v H queue.splitLevel P) ∨
        (∀ n ∈ ownershipInputClusterModes P, H ≤ frequencyMagnitude n) ∧
          HeatInputVelocityParent u r v M queue.splitLevel P) := by
  obtain ⟨i, hi, q, hq, hhit, x, hx, hfresh, hxt, hnext⟩ := h.event_before_hit
  obtain ⟨P, hP, hne, v, hv, hevent, htime, hfirst, hparent⟩ :=
    split.resolve hr hs hH hM hq.2.le hx hxt
  exact ⟨i, hi, q, hq, hhit, x, hx, hfresh, hxt, hnext, P, hP, hne, v, hv,
    split.contactEvent_of_subset hx hP hevent, htime, hfirst, hparent⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
