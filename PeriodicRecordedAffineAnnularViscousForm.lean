import PeriodicRecordedAffineAnnularFactoredForces
import PeriodicRecordedAffineAnnularDiffusion

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem periodicTerminalAnnularCutoffSplitSource_eq_viscousForm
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
    let w (x : Space) := u (x, clock z.2)
    let c := velocityFourierCoeff w
    let v := periodicTerminalAnnularVelocity O w
    let X := B z.2 z.1 + center z.2
    let A := spatialTranspose (B z.2).toContinuousLinearMap
    let d := fderiv ℝ v X (B' z.2 z.1 + center' z.2 - σ • U z.2 X)
    let high := periodicTerminalSectionRead O
      (fullConvection c c - fullConvection (velocityFourierCoeff (U z.2)) c) X
    let lowError := periodicTerminalAnnularLowCommutator O (U z.2) w X
    periodicTerminalAnnularCutoffSplitSource ν σ O clock B center center' B' U χ u z =
      χ z.1 • (spatialTranspose (B' z.2) (v X) +
        A (σ • (ν • spatialLaplacian v X - spatialGradient (periodicTerminalAnnularPressure O c) X -
          high + lowError) + d)) := by
  intro clock B σ U F' center' B' w c v X A d high lowError
  let p := spatialGradient (periodicTerminalAnnularPressure O c) X
  let wrap (lap : Space) := χ z.1 • (spatialTranspose (B' z.2) (v X) +
    A (σ • (lap - p - high + lowError) + d))
  have hF : periodicTerminalAnnularCutoffSplitSource ν σ O clock B center center' B' U χ u z =
      wrap (periodicTerminalSectionRead O (fun k => -(viscousRate ν k : ℂ) • c k) X) :=
    periodicTerminalAnnularCutoffSplitSource_eq_factored ν σ O clock B center center' B' U χ u z
  have hLap : periodicTerminalSectionRead O (fun k => -(viscousRate ν k : ℂ) • c k) X =
      ν • spatialLaplacian v X := periodicTerminalSectionRead_viscous_eq_spatialLaplacian ν O c X
  exact hF.trans (congrArg wrap hLap)

#print axioms periodicTerminalAnnularCutoffSplitSource_eq_viscousForm

end NavierStokes
