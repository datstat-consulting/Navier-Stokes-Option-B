import PeriodicCoreStrictPaymentPrefix
import PeriodicReceiverSourceExpansion

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {exit : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : exit.RegeneratedInputRegistries b payment} {basePoint : Space}

/-- The preassigned above-floor core parents enter the expanded receiver;
    their incident bands remain available whenever a parent is active. -/
theorem coreStrictParents_admitted
    (ret : RegeneratedRetest regs basePoint) (events : Finset FloorTaylorEvent)
    (hevents : ∀ x ∈ events, r < x.2 ∧
      ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n) :
    let wide := ret.addSourceEvents events
    ret.events ⊆ wide.events ∧ events ⊆ wide.events ∧
      ∀ x ∈ events, ∀ active : Finset FloorTaylorEvent, x ∈ active →
      ∀ j ∈ x.1, ∀ n ∈ ownershipInputPacketModes j, n ≠ 0 →
      ∀ k : ℤ, n ∈ periodicDyadicBandModes k → k ∈ wide.shells ∧ Sum.inr x ∈ wide.hull active k := by
  intro wide
  refine ⟨ret.events_subset_addSourceEvents events, ?_, ?_⟩
  · intro x hx
    rcases ret.addSourceEvents_admitted_or_below events hx with hadmitted | ⟨n, hn, hbelow⟩
    · exact Finset.mem_union_right _ hadmitted
    · exact (hbelow.not_ge ((hevents x hx).2 n hn)).elim
  · intro x hx active hactive j hj n hn hnzero k hk
    exact ret.addSourceEvents_band_has_trace events hx (hevents x hx).2 hactive hj hn hnzero hk

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
