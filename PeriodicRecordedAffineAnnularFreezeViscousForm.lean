import PeriodicRecordedAffineAnnularFrozenSliceMomentum
import PeriodicRecordedAffineAnnularViscousForm

open scoped ContDiff

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
theorem periodicTerminalAnnularCutoffViscousForm_eq_frozenCore
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (z : Spacetime) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let σ := (scale : ℝ)⁻¹ ^ 2
    let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let F' (t : ℝ) := σ • (fderiv ℝ (U t) (center t)).comp (F t).toContinuousLinearMap
    let center' (t : ℝ) := σ • U t (center t)
    let B' (t : ℝ) := (scale : ℝ)⁻¹ • F' t
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let P := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
    let L := spatialTranspose ((F z.2).symm.toContinuousLinearMap.comp (F' z.2))
    let low := parabolicAffineRemainderDrift scale (F z.2) (U z.2) (center z.2)
    let w (x : Space) := u (x, clock z.2)
    let c := velocityFourierCoeff w
    let v := periodicTerminalAnnularVelocity O w
    let X := B z.2 z.1 + center z.2
    let A := spatialTranspose (B z.2).toContinuousLinearMap
    let d := fderiv ℝ v X (B' z.2 z.1 + center' z.2 - σ • U z.2 X)
    let high := periodicTerminalSectionRead O
      (fullConvection c c - fullConvection (velocityFourierCoeff (U z.2)) c) X
    let lowError := periodicTerminalAnnularLowCommutator O (U z.2) w X
    χ z.1 • (spatialTranspose (B' z.2) (v X) +
        A (σ • (ν • spatialLaplacian v X - spatialGradient (periodicTerminalAnnularPressure O c) X -
          high + lowError) + d)) =
      χ z.1 • (L (W z) + ν • affineDiffusion (F z.2) W z - σ • spatialPressureGradient P z -
        spatialFDeriv W z (low z.1)) + periodicTerminalAnnularCutoffHigh M scale origin O F center χ u z +
        periodicTerminalAnnularCutoffLowError M scale origin O F center χ u z := by
  rcases z with ⟨y, t⟩
  intro clock B σ U F' center' B' W P L low w c v X A d high lowError
  let e := F t
  let pO := periodicTerminalAnnularPressure O c
  have hv : ContDiff ℝ ∞ v := smooth_periodicTerminalAnnularVelocity O w
  have hp : ContDiff ℝ ∞ pO := Complex.reCLM.contDiff.comp (smooth_scalarPolynomial O _)
  exact terminalAnnular_frozenChart_cutoff_force_of_slice_eq ν scale e v pO (U t) hv hp (center t) y t
    (χ y) high lowError W P rfl rfl

#print axioms periodicTerminalAnnularCutoffViscousForm_eq_frozenCore

end NavierStokes
