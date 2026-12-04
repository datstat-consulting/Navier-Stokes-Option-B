import PeriodicAffineResidualKernel

open MeasureTheory Set

namespace NavierStokes

/-- The coefficient multiplying one low-frequency velocity coordinate
    in the compact affine-source receiver. -/
noncomputable def affineResidualReceiverKernel (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (n : WaveVector) (j : Fin 3) (y : Space) (i : Fin 3) : ℂ :=
  let B := a⁻¹ • e.toContinuousLinearMap
  let P := (B.comp e.symm.toContinuousLinearMap) (basis j)
  let Q := ((B.comp (fderiv ℝ Ψ y)).comp e.symm.toContinuousLinearMap) (basis j)
  (a⁻¹ ^ 2 : ℂ) * (P i : ℂ) * (modeCharacter n center * modePhase n (e (Ψ y))) +
    (a⁻¹ : ℂ) * (Q i : ℂ) * modeCharacterTaylorRemainder n center (center + B y)

/-- The affine receiver is exactly linear in the finite Fourier
    coefficients of the low input. -/
theorem affineLowReceiver_eq_fourier_sum {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (M a : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (Ψ : Space → Space) (y : Space) (i : Fin 3) :
    (parabolicAffineLowReceiver a e (periodicLowFrequencyVelocity M u) center Ψ y i : ℂ) =
      ∑ j : Fin 3, ∑ n ∈ annularCutoffModes M,
        velocityFourierCoeff u n j * affineResidualReceiverKernel a e center Ψ n j y i := by
  let U := periodicLowFrequencyVelocity M u
  let B : Space →L[ℝ] Space := a⁻¹ • e.toContinuousLinearMap
  let A := fderiv ℝ U center
  let R := spatialAffineRemainder U center (B y)
  let P := B.comp e.symm.toContinuousLinearMap
  let Q := (B.comp (fderiv ℝ Ψ y)).comp e.symm.toContinuousLinearMap
  have hreceiver : (parabolicAffineLowReceiver a e U center Ψ y i : ℂ) =
      (a⁻¹ ^ 2 : ℂ) * (P (A (e (Ψ y))) i : ℂ) + (a⁻¹ : ℂ) * (Q R i : ℂ) := by
    simp only [parabolicAffineLowReceiver, parabolicAffineLowAdjoint, parabolicAffineRemainderDrift,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_pow, P, Q, B, A, R]
    rfl
  have hA (j : Fin 3) : (A (e (Ψ y)) j : ℂ) =
      ∑ n ∈ annularCutoffModes M, velocityFourierCoeff u n j *
        (modeCharacter n center * modePhase n (e (Ψ y))) :=
    complex_fderiv_lowFrequencyVelocity_apply hu M center (e (Ψ y)) j
  have hR (j : Fin 3) : (R j : ℂ) =
      ∑ n ∈ annularCutoffModes M, velocityFourierCoeff u n j *
        modeCharacterTaylorRemainder n center (center + B y) := by
    simpa only [R, add_sub_cancel_left] using
      periodicLowFrequencyVelocity_taylor_eq_sum hu M center (center + B y) j
  rw [hreceiver, complex_coordinate_linearMap P (A (e (Ψ y))) i, complex_coordinate_linearMap Q R i]
  simp_rw [hA, hR]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro n _
  dsimp only [affineResidualReceiverKernel, B, P, Q]
  ring

end NavierStokes
