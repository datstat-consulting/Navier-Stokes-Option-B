import PeriodicRecordedAffineAnnularFreezeViscousForm

open Set
open scoped ContDiff

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
private theorem periodicTerminalAnnularCutoffSplitSource_eq_uncutCore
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
    periodicTerminalAnnularCutoffSplitSource ν σ O clock B center center' B' U χ u z =
      χ z.1 • (L (W z) + ν • affineDiffusion (F z.2) W z - σ • spatialPressureGradient P z -
        spatialFDeriv W z (low z.1)) + periodicTerminalAnnularCutoffHigh M scale origin O F center χ u z +
        periodicTerminalAnnularCutoffLowError M scale origin O F center χ u z := by
  exact (periodicTerminalAnnularCutoffSplitSource_eq_viscousForm ν M scale origin O F center χ u z).trans
    (periodicTerminalAnnularCutoffViscousForm_eq_frozenCore ν M scale origin O F center χ u z)


set_option maxRecDepth 4096 in
set_option maxHeartbeats 3300000 in
/-- In the original moving-test equation, the projected high source and
    the low correction occur with the standard cutoff and affine terms
    evaluated on the preprojected velocity and pressure. -/
theorem periodicTerminalAnnularCutoffSplitSource_eq_normalized
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (u : Velocity) (z : Spacetime) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let σ := (scale : ℝ)⁻¹ ^ 2
    let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let F' (t : ℝ) := σ • (fderiv ℝ (U t) (center t)).comp (F t).toContinuousLinearMap
    let center' (t : ℝ) := σ • U t (center t)
    let B' (t : ℝ) := (scale : ℝ)⁻¹ • F' t
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let P := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
    let V : Velocity := fun q => χ q.1 • W q
    let Q : Pressure := fun q => χ q.1 * P q
    let L := spatialTranspose ((F z.2).symm.toContinuousLinearMap.comp (F' z.2))
    let low := parabolicAffineRemainderDrift scale (F z.2) (U z.2) (center z.2)
    periodicTerminalAnnularCutoffSplitSource ν σ O clock B center center' B' U χ u z =
      L (V z) + ν • affineDiffusion (F z.2) V z - σ • spatialPressureGradient Q z -
        spatialFDeriv V z (χ z.1 • low z.1) + affineLowFrequencyCutoffResidual (F z.2) ν σ χ W P low z +
        periodicTerminalAnnularCutoffHigh M scale origin O F center χ u z +
        periodicTerminalAnnularCutoffLowError M scale origin O F center χ u z := by
  intro clock B σ U F' center' B' W P V Q L low
  let t := z.2
  let y := z.1
  let e := F t
  have hX : ContDiff ℝ ∞ (fun x : Space => B t x + center t) := (B t).contDiff.add contDiff_const
  have hW : ContDiff ℝ ∞ (fun x => W (x, t)) := (spatialTranspose (B t).toContinuousLinearMap).contDiff.comp
    ((smooth_periodicTerminalAnnularVelocity O (fun x => u (x, clock t))).comp hX)
  have hp : ContDiff ℝ ∞ (periodicTerminalAnnularPressure O (velocityFourierCoeff (fun x => u (x, clock t)))) :=
    Complex.reCLM.contDiff.comp (smooth_scalarPolynomial O _)
  have hP : DifferentiableAt ℝ (fun x => P (x, t)) y := (hp.comp hX).differentiable (by simp) y
  have hh : periodicTerminalAnnularCutoffSplitSource ν σ O clock B center center' B' U χ u z =
      χ y • (L (W z) + ν • affineDiffusion e W z - σ • spatialPressureGradient P z -
        spatialFDeriv W z (low y)) + periodicTerminalAnnularCutoffHigh M scale origin O F center χ u z +
        periodicTerminalAnnularCutoffLowError M scale origin O F center χ u z :=
    periodicTerminalAnnularCutoffSplitSource_eq_uncutCore ν M scale origin O F center χ u z
  have hCore := terminalAnnular_cutoff_spatial_algebra χ hχ e ν σ W P low z hW hP L
  exact hh.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) hCore.symm rfl) rfl)

#print axioms periodicTerminalAnnularCutoffSplitSource_eq_normalized

end NavierStokes
