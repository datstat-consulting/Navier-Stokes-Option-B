import PeriodicRecordedAffineWeightedAnnularForces
import PeriodicRecordedAffineAnnularFrozenSliceMomentum

open scoped ContDiff

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
/-- The derivative of the weighted cutoff field has the normalized
    physical force decomposition. The same output weights are used in
    the pressure, the high interaction, and the low commutator. -/
theorem periodicTerminalWeightedAnnularCutoffMomentum_eq_normalized
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ) (O : Finset WaveVector)
    (g dg : ℝ → WaveVector → ℝ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (u : Velocity) (y : Space) (t : ℝ) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let σ := (scale : ℝ)⁻¹ ^ 2
    let U (r : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock r))
    let F' (r : ℝ) := σ • (fderiv ℝ (U r) (center r)).comp (F r).toContinuousLinearMap
    let center' (r : ℝ) := σ • U r (center r)
    let B' (r : ℝ) := (scale : ℝ)⁻¹ • F' r
    let A (r : ℝ) := spatialTranspose (B r).toContinuousLinearMap
    let X (z : Spacetime) := B z.2 z.1 + center z.2
    let c (r : ℝ) := velocityFourierCoeff fun x => u (x, clock r)
    let v (r : ℝ) := periodicTerminalWeightedSectionRead O (g r) (c r)
    let p (r : ℝ) := periodicTerminalWeightedAnnularPressure O (g r) (c r)
    let W : Velocity := fun z => A z.2 (v z.2 (X z))
    let P : Pressure := fun z => p z.2 (X z)
    let V : Velocity := fun z => χ z.1 • W z
    let Q : Pressure := fun z => χ z.1 * P z
    let L := spatialTranspose ((F t).symm.toContinuousLinearMap.comp (F' t))
    let low := parabolicAffineRemainderDrift scale (F t) (U t) (center t)
    let cLow := fullConvection (velocityFourierCoeff (U t)) (c t)
    let high := periodicTerminalWeightedSectionRead O (g t) (fullConvection (c t) (c t) - cLow) (X (y, t))
    let lowError := fderiv ℝ (v t) (X (y, t)) (U t (X (y, t))) -
      periodicTerminalWeightedSectionRead O (g t) cLow (X (y, t))
    let rate := periodicTerminalWeightedSectionRead O (dg t) (c t) (X (y, t))
    periodicTerminalWeightedAnnularCutoffMomentum ν σ O g dg clock B center center' B' χ u (y, t) =
      L (V (y, t)) + ν • affineDiffusion (F t) V (y, t) - σ • spatialPressureGradient Q (y, t) -
        spatialFDeriv V (y, t) (χ y • low y) +
        affineLowFrequencyCutoffResidual (F t) ν σ χ W P low (y, t) -
        χ y • A t (σ • high) + χ y • A t (σ • lowError) + χ y • A t rate := by
  intro clock B σ U F' center' B' A X c v p W P V Q L low cLow high lowError rate
  let x := X (y, t)
  let D := fderiv ℝ (v t) x
  let rhs := periodicTerminalWeightedSectionRead O (g t) (fourierRhs ν (c t)) x
  let force := ν • spatialLaplacian (v t) x - spatialGradient (p t) x - high + lowError
  have hForce : rhs + D (U t x) = force := by
    change periodicTerminalWeightedSectionRead O (g t) (fourierRhs ν (c t)) x +
      D (U t x) = force
    rw [periodicTerminalWeightedSectionRead_fourierRhs_eq]
    change _ = ν • spatialLaplacian (v t) x - spatialGradient (p t) x -
      periodicTerminalWeightedSectionRead O (g t) (fullConvection (c t) (c t) - cLow) x +
        (D (U t x) - periodicTerminalWeightedSectionRead O (g t) cLow x)
    rw [periodicTerminalWeightedSectionRead_sub]
    abel
  have hShift :
      σ • rhs + rate + D (B' t y + center' t) =
        (σ • force + D (B' t y + center' t - σ • U t x)) + rate := by
    rw [← hForce, smul_add, map_sub, map_smul]
    abel
  have hV : ContDiff ℝ ∞ (v t) := smooth_periodicTerminalSectionRead O _
  have hP : ContDiff ℝ ∞ (p t) := Complex.reCLM.contDiff.comp (smooth_scalarPolynomial O _)
  have hUncut := terminalAnnular_frozenChart_cutoff_force_of_slice_eq ν scale (F t)
    (v t) (p t) (U t) hV hP (center t) y t (χ y) high lowError W P rfl rfl
  change χ y • (spatialTranspose (B' t) (v t x) +
      A t (σ • force + D (B' t y + center' t - σ • U t x))) =
    χ y • (L (W (y, t)) + ν • affineDiffusion (F t) W (y, t) -
      σ • spatialPressureGradient P (y, t) - spatialFDeriv W (y, t) (low y)) +
      -(χ y • A t (σ • high)) + χ y • A t (σ • lowError) at hUncut
  have hX : ContDiff ℝ ∞ (fun x : Space => B t x + center t) := (B t).contDiff.add contDiff_const
  have hW : ContDiff ℝ ∞ (fun x => W (x, t)) := (A t).contDiff.comp (hV.comp hX)
  have hPs : DifferentiableAt ℝ (fun x => P (x, t)) y := (hP.comp hX).differentiable (by simp) y
  have hCut := terminalAnnular_cutoff_spatial_algebra χ hχ (F t) ν σ W P low (y, t) hW hPs L
  change L (V (y, t)) + ν • affineDiffusion (F t) V (y, t) -
      σ • spatialPressureGradient Q (y, t) - spatialFDeriv V (y, t) (χ y • low y) +
      affineLowFrequencyCutoffResidual (F t) ν σ χ W P low (y, t) =
    χ y • (L (W (y, t)) + ν • affineDiffusion (F t) W (y, t) -
      σ • spatialPressureGradient P (y, t) - spatialFDeriv W (y, t) (low y)) at hCut
  change χ y • (spatialTranspose (B' t) (v t x) +
    A t (σ • rhs + rate + D (B' t y + center' t))) = _
  rw [hShift, map_add, ← add_assoc, smul_add, hUncut, ← hCut]
  all_goals simp only [sub_eq_add_neg]

#print axioms periodicTerminalWeightedAnnularCutoffMomentum_eq_normalized

end NavierStokes
