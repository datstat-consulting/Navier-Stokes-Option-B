import PeriodicRecordedAffineAnnularFactoredForces
import PeriodicAffineLowCutoffShell

namespace NavierStokes

/-- The exact annular cutoff momentum source after the cutoff-pressure
    gradient is removed by a Leray-adjoint test. -/
noncomputable def periodicTerminalAnnularCutoffNonPressureSource
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (z : Spacetime) : Space :=
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let σ := (scale : ℝ)⁻¹ ^ 2
  let U := periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))
  let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
  let P := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
  let cut : Velocity := fun q => χ q.1 • W q
  let e := F z.2
  let F' := σ • (fderiv ℝ U (center z.2)).comp e.toContinuousLinearMap
  let L := spatialTranspose (e.symm.toContinuousLinearMap.comp F')
  let drift := parabolicAffineRemainderDrift scale e U (center z.2)
  L (cut z) + ν • affineDiffusion e cut z - spatialFDeriv cut z (χ z.1 • drift z.1) +
    affineLowFrequencyCutoffResidual e ν σ χ W P drift z +
    periodicTerminalAnnularCutoffHigh M scale origin O F center χ u z +
    periodicTerminalAnnularCutoffLowError M scale origin O F center χ u z

end NavierStokes
