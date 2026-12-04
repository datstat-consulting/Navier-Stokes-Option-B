import PeriodicAffineReceiverKernelBound

open MeasureTheory Set

namespace NavierStokes

/-- Keep the inverse parabolic-scale factors in the affine receiver bound. -/
theorem norm_affineResidualReceiverKernel_le_scaled
    {a E R N : ℝ} (ha : 0 < a) (hE : 1 ≤ E) (hR : 0 ≤ R) (hN : 0 ≤ N)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E) (center : Space) (Ψ : Space → Space)
    (n : WaveVector) (hn : ‖modePhase n‖ ≤ N) (j i : Fin 3) (y : Space)
    (hcore : y ∈ tsupport Ψ → ‖e y‖ ≤ R) :
    ‖affineResidualReceiverKernel a e center Ψ n j y i‖ ≤
      (a⁻¹ ^ 3 * E ^ 3 * N + a⁻¹ ^ 2 * E ^ 2 * (2 + a⁻¹ * N * R)) *
        (‖Ψ y‖ + ‖fderiv ℝ Ψ y‖) := by
  let I := a⁻¹
  let B : Space →L[ℝ] Space := I • e.toContinuousLinearMap
  have hI : 0 ≤ I := inv_nonneg.mpr ha.le
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hB : ‖B‖ ≤ I * E := by
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg hI]
    exact mul_le_mul_of_nonneg_left he hI
  by_cases hy : y ∈ tsupport Ψ
  · have hBy : ‖B y‖ ≤ I * R := by
      dsimp only [B]
      rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hI]
      exact mul_le_mul_of_nonneg_left (hcore hy) hI
    have h1 : I ^ 2 * ‖B‖ * ‖e.symm.toContinuousLinearMap‖ * ‖modePhase n‖ *
        ‖e.toContinuousLinearMap‖ ≤ I ^ 3 * E ^ 3 * N := by
      calc
        _ ≤ I ^ 2 * (I * E) * E * N * E := by gcongr
        _ = _ := by ring
    have h2 : I * ‖B‖ * ‖e.symm.toContinuousLinearMap‖ *
        (2 + ‖modePhase n‖ * ‖B y‖) ≤ I ^ 2 * E ^ 2 * (2 + I * N * R) := by
      calc
        _ ≤ I * (I * E) * E * (2 + N * (I * R)) := by gcongr
        _ = _ := by ring
    have hbase := norm_affineResidualReceiverKernel_le a e center Ψ n j i y
    change ‖affineResidualReceiverKernel a e center Ψ n j y i‖ ≤ _ at hbase
    rw [show ‖a⁻¹‖ = I from Real.norm_of_nonneg hI] at hbase
    change ‖affineResidualReceiverKernel a e center Ψ n j y i‖ ≤
      (I ^ 3 * E ^ 3 * N + I ^ 2 * E ^ 2 * (2 + I * N * R)) *
        (‖Ψ y‖ + ‖fderiv ℝ Ψ y‖)
    refine hbase.trans ?_
    have htest := mul_le_mul_of_nonneg_right h1 (norm_nonneg (Ψ y))
    have hderiv := mul_le_mul_of_nonneg_right h2 (norm_nonneg (fderiv ℝ Ψ y))
    have hp1 := mul_nonneg (by positivity : 0 ≤ I ^ 3 * E ^ 3 * N) (norm_nonneg (fderiv ℝ Ψ y))
    have hp2 := mul_nonneg (by positivity : 0 ≤ I ^ 2 * E ^ 2 * (2 + I * N * R)) (norm_nonneg (Ψ y))
    nlinarith
  · have hΨ : Ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hD : fderiv ℝ Ψ y = 0 := fderiv_of_notMem_tsupport ℝ hy
    simp [affineResidualReceiverKernel, hΨ, hD]

end NavierStokes
