import PeriodicFloorWorkInputSplit
import PeriodicReceiverSourceExpansion

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
variable {N : ℕ} {M radius τ : ℝ}

/-- Include both chart events and their fixed side records in one finite
    source universe. -/
noncomputable def FlexibleFloorWorkSplitRegistry.expandedEvents
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) : Register := by
  classical
  exact queue.contactEvents ∪ split.contactEvents

set_option maxHeartbeats 3000000 in
/-- Adding the side registry preserves old records, installs every
    above-floor side trace, and keeps the enlarged hull in the cutoff. -/
theorem FlexibleFloorWorkSplitRegistry.expandedHull
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (ret : RegeneratedRetest regs basePoint)
    (hN : ret.taylorCutoff ≤ N) (hM : 8 * M ≤ periodicDyadicScale (N : ℤ)) :
    let expanded := ret.addSourceEvents split.expandedEvents
    ret.events ⊆ expanded.events ∧
      (∀ x ∈ split.contactEvents, x ∈ expanded.admittedHeatEvents ∨
        ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale) ∧
      (∀ k ∈ expanded.shells, periodicDyadicBandModes k ⊆ retainedRegistryInputModes N (expanded.receiverSignedSection N)) ∧
      (∀ x ∈ split.contactEvents,
        (∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n) →
        ∀ {active : Register}, x ∈ active → ∀ {j : OwnershipInputPacketIndex}, j ∈ x.1 →
        ∀ {n : WaveVector}, n ∈ ownershipInputPacketModes j → n ≠ 0 →
        ∀ {k : ℤ}, n ∈ periodicDyadicBandModes k → k ∈ expanded.shells ∧ Sum.inr x ∈ expanded.hull active k) := by
  classical
  intro expanded
  have hbound : ∀ x ∈ split.expandedEvents, ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * M := by
    intro x hx n hn
    rcases Finset.mem_union.mp hx with hx | hx
    · exact queue.contactEvents_frequency_le hx hn
    · exact split.contactEvents_frequency_le hx hn
  have hM' : 2 * (4 * M) ≤ periodicDyadicScale (N : ℤ) := by linarith only [hM]
  refine ⟨ret.events_subset_addSourceEvents split.expandedEvents, ?_, ?_, ?_⟩
  · intro x hx
    exact ret.addSourceEvents_admitted_or_below split.expandedEvents (Finset.mem_union_right _ hx)
  · intro k hk
    exact ret.band_subset_addSourceEvents_retainedInput split.expandedEvents hbound hN hM' hk
  · intro x hx hfloor active hactive j hj n hn hnzero k hk
    exact ret.addSourceEvents_band_has_trace split.expandedEvents (Finset.mem_union_right _ hx)
      hfloor hactive hj hn hnzero hk

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
