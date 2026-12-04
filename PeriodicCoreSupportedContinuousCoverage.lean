import PeriodicCoreSupportedCoverage
import PeriodicCoreContinuousSourceCoverage
import PeriodicCoreFilterContinuity

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- Supported-test coverage also covers the original physical core tests
    with any continuous detector. -/
theorem CoreSupportedSourceCoverage.to_continuous
    {T ν reset scale ρ charge K S level current : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    (hscale : 0 < scale) (O : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (events active : Finset FloorTaylorEvent)
    (hcoverage : CoreSupportedSourceCoverage (reset := reset) (scale := scale) (ρ := ρ)
      (charge := charge) (K := K) (S := S) (level := level) hu O J events active current) :
    CoreContinuousSourceCoverage (reset := reset) (scale := scale) (ρ := ρ)
      (charge := charge) (K := K) (S := S) (level := level) hu O J events active current := by
  intro origin finish hfinish hlo w hw hwidth p₀ p₂ p'₀ p'₂ Q C Q' C' z I start hp hQC hz hpoint hcharge
  have hclock : normalizedTime scale origin start = w := by
    dsimp only [start, normalizedTime, physicalTime]
    field_simp [hscale.ne']
    <;> ring
  have hmaps : MapsTo (normalizedTime scale origin) (Icc start finish) I := by
    intro t ht
    exact ⟨hw.1.le.trans (hclock.symm.trans_le (normalizedTime_monotone scale origin ht.1)),
      normalizedTime_monotone scale origin ht.2⟩
  have hfilter := continuousOn_periodicCoreComplexFilter_of_derivatives O p₀ p₂ p'₀ p'₂ Q C Q' C' hp hQC
  have hcont := continuousOn_periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z hmaps hfilter hz
  exact hcoverage origin finish hfinish hlo w hw hwidth (periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z)
    hcont hpoint (fun t _ i hi => periodicCorePhysicalSourceTest_repr_eq_zero_of_notMem O scale origin p₀ p₂ Q C z t i hi)
    hcharge

end NavierStokes
