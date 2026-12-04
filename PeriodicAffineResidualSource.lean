import PeriodicAffineResidualReceiver

open MeasureTheory Set

namespace NavierStokes

/-- The chart receiver kernel integrated against the second physical
    Fourier character. It depends on the chart and test, not on velocity. -/
noncomputable def affineResidualSourceKernel (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (z : PeriodicSourceIndex) : ℂ :=
  ∫ y, affineResidualReceiverKernel a e center Ψ z.1.1 z.1.2 y z.2.2 *
    modeCharacter z.2.1 ((a⁻¹ • e.toContinuousLinearMap) y + center)

private theorem continuous_affineResidualSourceIntegrand (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (z : PeriodicSourceIndex) :
    Continuous (fun y => affineResidualReceiverKernel a e center Ψ z.1.1 z.1.2 y z.2.2 *
      modeCharacter z.2.1 ((a⁻¹ • e.toContinuousLinearMap) y + center)) := by
  have hΨ' := hΨ.continuous
  have hD := hΨ.continuous_fderiv one_ne_zero
  have hQ : Continuous (fun y =>
      ((a⁻¹ • e.toContinuousLinearMap).comp (fderiv ℝ Ψ y)).comp e.symm.toContinuousLinearMap (basis z.1.2)) := by
    exact (a⁻¹ • e.toContinuousLinearMap).continuous.comp (hD.clm_apply continuous_const)
  have hphase : Continuous (fun y => modePhase z.1.1 (e (Ψ y))) :=
    (modePhase z.1.1).continuous.comp (e.continuous.comp hΨ')
  have hrem : Continuous (fun y => modeCharacterTaylorRemainder z.1.1 center
      (center + (a⁻¹ • e.toContinuousLinearMap) y)) := by
    unfold modeCharacterTaylorRemainder
    have hpos : Continuous (fun y : Space => center + (a⁻¹ • e.toContinuousLinearMap) y) :=
      continuous_const.add (a⁻¹ • e.toContinuousLinearMap).continuous
    exact (((smooth_modeCharacter z.1.1).continuous.comp hpos).sub continuous_const).sub
      (continuous_const.mul ((modePhase z.1.1).continuous.comp (hpos.sub continuous_const)))
  have hchar : Continuous (fun y => modeCharacter z.2.1 ((a⁻¹ • e.toContinuousLinearMap) y + center)) := by
    exact (smooth_modeCharacter z.2.1).continuous.comp
      ((a⁻¹ • e.toContinuousLinearMap).continuous.add continuous_const)
  dsimp only [affineResidualReceiverKernel]
  exact (((continuous_const.mul continuous_const).mul (continuous_const.mul hphase)).add
    ((continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply _).comp hQ))).mul hrem)).mul hchar

private theorem hasCompactSupport_affineResidualSourceIntegrand (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) {Ψ : Space → Space} (hΨc : HasCompactSupport Ψ) (z : PeriodicSourceIndex) :
    HasCompactSupport (fun y => affineResidualReceiverKernel a e center Ψ z.1.1 z.1.2 y z.2.2 *
      modeCharacter z.2.1 ((a⁻¹ • e.toContinuousLinearMap) y + center)) := by
  apply hΨc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport Ψ)
  intro y hy
  by_contra h
  apply hy
  simp [affineResidualReceiverKernel, image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h]

private theorem integrable_affineResidualSourceIntegrand (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (z : PeriodicSourceIndex) :
    Integrable (fun y => affineResidualReceiverKernel a e center Ψ z.1.1 z.1.2 y z.2.2 *
      modeCharacter z.2.1 ((a⁻¹ • e.toContinuousLinearMap) y + center)) :=
  (continuous_affineResidualSourceIntegrand a e center hΨ z).integrable_of_hasCompactSupport
    (hasCompactSupport_affineResidualSourceIntegrand a e center hΨc z)

/-- The Fourier coefficient of the affine receiver is an exact finite
    sum over the low input frequencies. -/
theorem affineFourierTestCoefficient_lowReceiver_eq_sum
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u) (M a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (k : WaveVector) (i : Fin 3) :
    affineFourierTestCoefficient (a⁻¹ • e.toContinuousLinearMap) center
      (parabolicAffineLowReceiver a e (periodicLowFrequencyVelocity M u) center Ψ) k i =
      ∑ j : Fin 3, ∑ n ∈ annularCutoffModes M,
        velocityFourierCoeff u n j * affineResidualSourceKernel a e center Ψ ((n, j), (k, i)) := by
  unfold affineFourierTestCoefficient
  simp_rw [affineLowReceiver_eq_fourier_sum hu M a e center Ψ]
  simp only [Finset.sum_mul]
  simp_rw [mul_assoc]
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun n _ =>
    (integrable_affineResidualSourceIntegrand a e center hΨ hΨc ((n, j), (k, i))).const_mul _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finset_sum _ (fun n _ =>
    (integrable_affineResidualSourceIntegrand a e center hΨ hΨc ((n, j), (k, i))).const_mul _)]
  apply Finset.sum_congr rfl
  intro n _
  dsimp only [affineResidualSourceKernel]
  exact integral_const_mul (velocityFourierCoeff u n j) (fun y =>
    affineResidualReceiverKernel a e center Ψ n j y i * modeCharacter k ((a⁻¹ • e.toContinuousLinearMap) y + center))

end NavierStokes
