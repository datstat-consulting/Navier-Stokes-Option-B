import PeriodicAffineCutoffNonPressureSource

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

/-- The cutoff momentum source with the full pressure gradient and
    the localized Taylor transport separated. The high-frequency source
    and every cutoff residual remain explicit. -/
noncomputable def periodicAffineLowCutoffNonDriftSource
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (p : Pressure) (z : Spacetime) : Space :=
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center B u
  let P := affinePressure clock center B p
  let Vcut : Velocity := fun q => χ q.1 • W q
  let e := F z.2
  let a : ℝ := scale
  let U := periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))
  let A := fderiv ℝ U (center z.2)
  let L := spatialTranspose (a⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)))
  let low := parabolicAffineRemainderDrift a e U (center z.2)
  let high := u (affineSpacetime clock center B z) - U (affineSpacetime clock center B z).1
  L (Vcut z) + ν • affineDiffusion e Vcut z -
    χ z.1 • spatialFDeriv W z (a⁻¹ • e.symm high) +
    affineLowFrequencyCutoffResidual e ν (a⁻¹ ^ 2) χ W P low z

/-- Adding back the localized Taylor transport isolates the remaining
    cutoff momentum source. -/
theorem periodicAffineLowCutoffNonPressureSource_add_drift
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (p : Pressure) (z : Spacetime) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let Vcut : Velocity := fun q => χ q.1 • W q
    let U := periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))
    let low := parabolicAffineRemainderDrift scale (F z.2) U (center z.2)
    periodicAffineLowCutoffNonPressureSource ν M scale origin F center χ u p z +
      spatialFDeriv Vcut z (χ z.1 • low z.1) =
        periodicAffineLowCutoffNonDriftSource ν M scale origin F center χ u p z := by
  intro clock B W Vcut U low
  unfold periodicAffineLowCutoffNonPressureSource periodicAffineLowCutoffNonDriftSource
  dsimp only
  module

end NavierStokes
