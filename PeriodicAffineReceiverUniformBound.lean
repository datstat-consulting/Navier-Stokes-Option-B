import PeriodicAffineReceiverKernelBound

open MeasureTheory Set

namespace NavierStokes

/-- A frame and core bound control each affine receiver coefficient uniformly
    in the chart center and the normalized scale. -/
theorem norm_affineResidualReceiverKernel_le_uniform
    {a E R N : ℝ} (ha : 1 ≤ a) (hE : 1 ≤ E) (hR : 0 ≤ R) (hN : 0 ≤ N)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E) (center : Space) (Ψ : Space → Space)
    (n : WaveVector) (hn : ‖modePhase n‖ ≤ N) (j i : Fin 3) (y : Space)
    (hcore : y ∈ tsupport Ψ → ‖e y‖ ≤ R) :
    ‖affineResidualReceiverKernel a e center Ψ n j y i‖ ≤
      (E ^ 3 * N + E ^ 2 * (2 + N * R)) * (‖Ψ y‖ + ‖fderiv ℝ Ψ y‖) := by
  let B : Space →L[ℝ] Space := a⁻¹ • e.toContinuousLinearMap
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hai : ‖a⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ha0.le)]
    exact inv_le_one_of_one_le₀ ha
  have hB : ‖B‖ ≤ E := by
    dsimp only [B]
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hai).trans he
  have hC : 0 ≤ E ^ 3 * N + E ^ 2 * (2 + N * R) := by positivity
  by_cases hy : y ∈ tsupport Ψ
  · have hBy : ‖B y‖ ≤ R := by
      dsimp only [B]
      rw [ContinuousLinearMap.smul_apply, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hai).trans (hcore hy)
    have h1 : ‖a⁻¹‖ ^ 2 * ‖B‖ * ‖e.symm.toContinuousLinearMap‖ * ‖modePhase n‖ *
        ‖e.toContinuousLinearMap‖ ≤ E ^ 3 * N := by
      calc
        _ ≤ 1 ^ 2 * E * E * N * E := by gcongr
        _ = _ := by ring
    have h2 : ‖a⁻¹‖ * ‖B‖ * ‖e.symm.toContinuousLinearMap‖ *
        (2 + ‖modePhase n‖ * ‖B y‖) ≤ E ^ 2 * (2 + N * R) := by
      calc
        _ ≤ 1 * E * E * (2 + N * R) := by gcongr
        _ = _ := by ring
    have h := norm_affineResidualReceiverKernel_le a e center Ψ n j i y
    dsimp only at h
    change ‖affineResidualReceiverKernel a e center Ψ n j y i‖ ≤ _ at h
    refine h.trans ?_
    have htest := mul_le_mul_of_nonneg_right h1 (norm_nonneg (Ψ y))
    have hderiv := mul_le_mul_of_nonneg_right h2 (norm_nonneg (fderiv ℝ Ψ y))
    have hp1 := mul_nonneg (by positivity : 0 ≤ E ^ 3 * N) (norm_nonneg (fderiv ℝ Ψ y))
    have hp2 := mul_nonneg (by positivity : 0 ≤ E ^ 2 * (2 + N * R)) (norm_nonneg (Ψ y))
    nlinarith
  · have hΨ : Ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hD : fderiv ℝ Ψ y = 0 := fderiv_of_notMem_tsupport ℝ hy
    simp [affineResidualReceiverKernel, hΨ, hD]

end NavierStokes
