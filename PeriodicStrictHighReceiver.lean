import PeriodicStrainHighFamilyReceiver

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

/-- The preselected union of annular first-crossing registries admits a
    strictly post-reset high-input record into the expanded receiver. -/
theorem AnnularHeatHighInputRecord.in_family_receiver
    {d duration W a q : ℝ} {D : Finset WaveVector} {e : FloorTaylorEvent}
    (ret : RegeneratedRetest regs basePoint) (J : Finset ℤ) (ratio : ℤ → ℝ)
    (stages : ∀ j ∈ J, AnnularHeatInputRegistry hu r s (periodicDyadicScale j) (ratio j) d duration)
    (registries : ∀ j hj, AnnularHeatHighInputRegistry (stages j hj) W)
    (j : ℤ) (hj : j ∈ J)
    (hfloor : heatInputFloor scale ≤ periodicDyadicScale j / 16)
    (hrecord : AnnularHeatHighInputRecord (registries j hj) a q D e) :
    e ∈ (ret.addSourceEvents (strainHighFamilyEvents scale J (fun j hj => (registries j hj).records))).events ∧
      e.2 ∈ Ioo r q := by
  obtain ⟨hereg, hne, htime, hbands, hcharge, htest⟩ := hrecord
  have hefloor : ∀ n ∈ ownershipInputClusterModes e.1, heatInputFloor scale ≤ frequencyMagnitude n := by
    intro n hn
    exact hfloor.trans (hbands n hn).1
  have hextra : e ∈ strainHighFamilyEvents scale J (fun j hj => (registries j hj).records) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, hereg⟩, hefloor⟩
  have hadmitted : e ∈ (ret.addSourceEvents
      (strainHighFamilyEvents scale J (fun j hj => (registries j hj).records))).admittedHeatEvents := by
    rcases ret.addSourceEvents_admitted_or_below
        (strainHighFamilyEvents scale J (fun j hj => (registries j hj).records)) hextra with hadmitted | ⟨n, hn, hbelow⟩
    · exact hadmitted
    · exact (hbelow.not_ge (hefloor n hn)).elim
  exact ⟨Finset.mem_union_right _ hadmitted, htime⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
