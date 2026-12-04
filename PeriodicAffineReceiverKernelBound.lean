import PeriodicAffinePacketBounds

open MeasureTheory Set

namespace NavierStokes

private theorem basis_norm_le_one (i : Fin 3) : ‖basis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases h : j = i <;> simp [basis, Pi.single_apply, h]

set_option maxHeartbeats 4000000 in
/-- Pointwise control of the affine receiver in terms of its test and
    derivative. The constant is independent of the chart center. -/
theorem norm_affineResidualReceiverKernel_le
    (a : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (Ψ : Space → Space)
    (n : WaveVector) (j i : Fin 3) (y : Space) :
    let B := a⁻¹ • e.toContinuousLinearMap
    ‖affineResidualReceiverKernel a e center Ψ n j y i‖ ≤
      (‖a⁻¹‖ ^ 2 * ‖B‖ * ‖e.symm.toContinuousLinearMap‖ * ‖modePhase n‖ *
        ‖e.toContinuousLinearMap‖) * ‖Ψ y‖ +
      (‖a⁻¹‖ * ‖B‖ * ‖e.symm.toContinuousLinearMap‖ *
        (2 + ‖modePhase n‖ * ‖B y‖)) * ‖fderiv ℝ Ψ y‖ := by
  let B : Space →L[ℝ] Space := a⁻¹ • e.toContinuousLinearMap
  let D := fderiv ℝ Ψ y
  let P := B (e.symm (basis j))
  let Q := B (D (e.symm (basis j)))
  have he : ‖e.symm (basis j)‖ ≤ ‖e.symm.toContinuousLinearMap‖ := by
    exact (e.symm.toContinuousLinearMap.le_opNorm (basis j)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (basis_norm_le_one j))
  have hp : ‖P i‖ ≤ ‖B‖ * ‖e.symm.toContinuousLinearMap‖ :=
    (norm_le_pi_norm P i).trans ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
  have hq : ‖Q i‖ ≤ ‖B‖ * (‖D‖ * ‖e.symm.toContinuousLinearMap‖) :=
    (norm_le_pi_norm Q i).trans ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))) (norm_nonneg _)))
  have hphase : ‖modePhase n (e (Ψ y))‖ ≤
      ‖modePhase n‖ * (‖e.toContinuousLinearMap‖ * ‖Ψ y‖) :=
    ((modePhase n).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (e.toContinuousLinearMap.le_opNorm _) (norm_nonneg _))
  have hrem := norm_modeCharacterTaylorRemainder_le n center (B y)
  have hmain : ‖affineResidualReceiverKernel a e center Ψ n j y i‖ ≤
      ‖a⁻¹‖ ^ 2 * ‖P i‖ * ‖modePhase n (e (Ψ y))‖ +
      ‖a⁻¹‖ * ‖Q i‖ * ‖modeCharacterTaylorRemainder n center (center + B y)‖ := by
    change ‖((a⁻¹ : ℝ) : ℂ) ^ 2 * (P i : ℂ) *
      (modeCharacter n center * modePhase n (e (Ψ y))) +
      (a⁻¹ : ℂ) * (Q i : ℂ) * modeCharacterTaylorRemainder n center (center + B y)‖ ≤ _
    have hfirst : ‖((a⁻¹ : ℝ) : ℂ) ^ 2 * (P i : ℂ) *
        (modeCharacter n center * modePhase n (e (Ψ y)))‖ =
        ‖a⁻¹‖ ^ 2 * ‖P i‖ * ‖modePhase n (e (Ψ y))‖ := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        norm_mul, norm_modeCharacter, one_mul]
    have hsecond : ‖(a⁻¹ : ℂ) * (Q i : ℂ) *
        modeCharacterTaylorRemainder n center (center + B y)‖ =
        ‖a⁻¹‖ * ‖Q i‖ * ‖modeCharacterTaylorRemainder n center (center + B y)‖ := by
      simp only [norm_mul, norm_inv, Complex.norm_real]
    rw [← hfirst, ← hsecond]
    exact norm_add_le _ _
  dsimp only
  calc
    _ ≤ ‖a⁻¹‖ ^ 2 * (‖B‖ * ‖e.symm.toContinuousLinearMap‖) *
          (‖modePhase n‖ * (‖e.toContinuousLinearMap‖ * ‖Ψ y‖)) +
        ‖a⁻¹‖ * (‖B‖ * (‖D‖ * ‖e.symm.toContinuousLinearMap‖)) *
          (2 + ‖modePhase n‖ * ‖B y‖) := by
      refine hmain.trans (add_le_add ?_ ?_)
      · gcongr
      · gcongr
    _ = _ := by dsimp only [D, B]; ring

end NavierStokes
