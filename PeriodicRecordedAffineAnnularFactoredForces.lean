import PeriodicRecordedAffineAnnularMovingTest

namespace NavierStokes

/-- Read the forward velocity on the actual physical section before the
    affine pullback and the spatial cutoff. -/
noncomputable def periodicTerminalAnnularForward (O : Finset WaveVector) (u : Velocity) : Velocity :=
  fun z => periodicTerminalAnnularVelocity O (fun x => u (x, z.2)) z.1

/-- Read the original velocity stress pressure on the same output section. -/
noncomputable def periodicTerminalAnnularForwardPressure (O : Finset WaveVector) (u : Velocity) : Pressure :=
  fun z => periodicTerminalAnnularPressure O (velocityFourierCoeff (fun x => u (x, z.2))) z.1

/-- High-first-input convection with its output projected onto the actual
    velocity section, in the cutoff affine one-form equation. -/
noncomputable def periodicTerminalAnnularCutoffHigh
    (M : ℝ) (scale : ℝˣ) (origin : ℝ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (χ : Space → ℝ) (u : Velocity) (z : Spacetime) : Space :=
  let B := parabolicFrame (fun _ => scale) F
  let w (x : Space) := u (x, physicalTime scale origin z.2)
  let c := velocityFourierCoeff w
  let low := periodicLowFrequencyVelocity M w
  let C := fullConvection c c - fullConvection (velocityFourierCoeff low) c
  show Space from -(χ z.1 • spatialTranspose (B z.2).toContinuousLinearMap
    ((scale : ℝ)⁻¹ ^ 2 • periodicTerminalSectionRead O C (B z.2 z.1 + center z.2)))

/-- The low projection commutator in the same cutoff affine equation. -/
noncomputable def periodicTerminalAnnularCutoffLowError
    (M : ℝ) (scale : ℝˣ) (origin : ℝ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (χ : Space → ℝ) (u : Velocity) (z : Spacetime) : Space :=
  let B := parabolicFrame (fun _ => scale) F
  let w (x : Space) := u (x, physicalTime scale origin z.2)
  let low := periodicLowFrequencyVelocity M w
  χ z.1 • spatialTranspose (B z.2).toContinuousLinearMap
    ((scale : ℝ)⁻¹ ^ 2 • periodicTerminalAnnularLowCommutator O low w (B z.2 z.1 + center z.2))

private theorem annular_projection_force_add (lap grad raw high low : Space) :
    lap - grad - raw + (raw - high) + low = lap - grad - high + low := by
  abel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
/-- In the moving equation the high projection error combines with the original high term.
    The resulting force keeps the physical annular output and the signed low commutator. -/
theorem periodicTerminalAnnularCutoffSplitSource_eq_factored
    (ν σ : ℝ) (O : Finset WaveVector) (clock : ℝ → ℝ) (B : ℝ → Space ≃L[ℝ] Space)
    (center center' : ℝ → Space) (B' : ℝ → Space →L[ℝ] Space)
    (U : ℝ → Space → Space) (χ : Space → ℝ) (u : Velocity) (z : Spacetime) :
    let t := z.2
    let y := z.1
    let w (x : Space) := u (x, clock t)
    let c := velocityFourierCoeff w
    let X := B t y + center t
    let v := periodicTerminalAnnularVelocity O w
    let D := fderiv ℝ v X
    let C := fullConvection c c - fullConvection (velocityFourierCoeff (U t)) c
    let lap := periodicTerminalSectionRead O (fun k => -(viscousRate ν k : ℂ) • c k) X
    let p := spatialGradient (periodicTerminalAnnularPressure O c) X
    let high := periodicTerminalSectionRead O C X
    let low := periodicTerminalAnnularLowCommutator O (U t) w X
    periodicTerminalAnnularCutoffSplitSource ν σ O clock B center center' B' U χ u z =
      χ y • (spatialTranspose (B' t) (v X) + spatialTranspose (B t).toContinuousLinearMap
        (σ • (lap - p - high + low) + D (B' t y + center' t - σ • U t X))) := by
  intro t y w c X v D C lap p high low
  let raw := fderiv ℝ w X (w X - U t X)
  exact congrArg (fun f : Space => χ y • (spatialTranspose (B' t) (v X) +
    spatialTranspose (B t).toContinuousLinearMap (σ • f + D (B' t y + center' t - σ • U t X))))
      (annular_projection_force_add lap p raw high low)

#print axioms periodicTerminalAnnularCutoffSplitSource_eq_factored

end NavierStokes
