import PeriodicStrainUniformHighParents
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

/-- Assemble all preselected annular parent families, retaining events whose
    input modes meet the receiver's root-scale floor. -/
noncomputable def strainHighFamilyEvents (scale : ℝ) (J : Finset ℤ)
    (parents : ∀ j ∈ J, Finset FloorTaylorEvent) : Finset FloorTaylorEvent :=
  (J.attach.biUnion fun j => parents j.1 j.2).filter fun x =>
    ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n

/-- A recorded strain interaction from any selected annulus survives in the
    receiver expanded by the single family fixed before the crossing. -/
theorem StrainHeatHighParentRecord.in_family_receiver
    {heatScale ratio d duration a q : ℝ} {D : Finset WaveVector}
    (ret : RegeneratedRetest regs basePoint)
    (J : Finset ℤ) (parents : ∀ j ∈ J, Finset FloorTaylorEvent)
    (j : ℤ) (hj : j ∈ J)
    (stage : AnnularHeatInputRegistry hu r s heatScale ratio d duration)
    (hfloor : ∀ x ∈ parents j hj, ∀ n ∈ ownershipInputClusterModes x.1,
      heatInputFloor scale ≤ frequencyMagnitude n)
    (hrecord : StrainHeatHighParentRecord stage (parents j hj) a q D) :
    StrainHeatHighParentRecord stage
      (ret.addSourceEvents (strainHighFamilyEvents scale J parents)).events a q D := by
  obtain ⟨v, hheat, Q, hQ, hQmass, second, P, hPQ, hPne, hPmass, x, hx, hcluster, hglobal⟩ := hrecord
  have hextra : x ∈ strainHighFamilyEvents scale J parents := by
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, hx⟩
    · exact hfloor x hx
  have hadmitted : x ∈ (ret.addSourceEvents (strainHighFamilyEvents scale J parents)).admittedHeatEvents := by
    rcases ret.addSourceEvents_admitted_or_below (strainHighFamilyEvents scale J parents) hextra with hadmitted | ⟨n, hn, hbelow⟩
    · exact hadmitted
    · exact (hbelow.not_ge (hfloor x hx n hn)).elim
  exact ⟨v, hheat, Q, hQ, hQmass, second, P, hPQ, hPne, hPmass,
    x, Finset.mem_union_right _ hadmitted, hcluster, hglobal⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
