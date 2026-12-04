import PeriodicUnrestrictedL2SourceCoverage

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- A preassigned source registry remains valid when its regular horizon is
    shortened. -/
theorem UnrestrictedPhysicalL2SourceCoverage.mono_horizon
    {T ν horizon shorter charge bound : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {J : Finset OwnershipSpatialSourceIndex}
    (hcoverage : UnrestrictedPhysicalL2SourceCoverage hu horizon charge bound J) (hshort : shorter ≤ horizon) :
    UnrestrictedPhysicalL2SourceCoverage hu shorter charge bound J := by
  intro a b ha hab hb G hG hnorm hwork
  exact hcoverage ha hab (hb.trans hshort) G hG hnorm hwork

end NavierStokes
