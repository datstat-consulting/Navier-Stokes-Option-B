import PeriodicAffineLinearProfileSampling

namespace NavierStokes

/-- The undifferentiated part of the linear-input profile, repeated over
    the two velocity component indices. -/
noncomputable def affineLinearUndifferentiatedProfile (scale : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (k : WaveVector) : ℝ :=
  ∑ _j : Fin 3, ∑ _i : Fin 3, ∑ h : Fin 3,
    ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center (fun y => (e (Ψ y) h : ℂ)) k‖

/-- The derivative part of the linear-input profile, multiplied by a
    normalized chart coordinate. -/
noncomputable def affineLinearDerivativeProfile (scale : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (k : WaveVector) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3,
    ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
      (fun y => affineKernelTestComponent scale e Ψ j i y * (((scale⁻¹ • e.toContinuousLinearMap) y) h : ℂ)) k‖

set_option maxHeartbeats 6000000 in
/-- The first-frequency profile is dominated by the two sampled test
    families with their inverse root-scale factors. -/
theorem affineKernelLinearProfile_le_families
    {scale E : ℝ} (hscale : 0 < scale) (hE : 1 ≤ E)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E) (center : Space) (Ψ : Space → Space) (k : WaveVector) :
    affineKernelLinearProfile scale e center Ψ k ≤
      (3 * scale⁻¹ ^ 3 * E ^ 2) * affineLinearUndifferentiatedProfile scale e center Ψ k +
      (3 * scale⁻¹) * affineLinearDerivativeProfile scale e center Ψ k := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let α : ℝ := 3 * scale⁻¹ ^ 3 * E ^ 2
  let β : ℝ := 3 * scale⁻¹
  let U : ℝ := ∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => (e (Ψ y) h : ℂ)) k‖
  let V (j i : Fin 3) : ℝ := ∑ h : Fin 3,
    ‖affineScalarFourierTest B center (fun y => affineKernelTestComponent scale e Ψ j i y * (B y h : ℂ)) k‖
  have hnorm : ‖(scale⁻¹ : ℂ)‖ = scale⁻¹ := by
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscale.le]
  have hnormSq : ‖(scale⁻¹ ^ 2 : ℂ)‖ = scale⁻¹ ^ 2 := by
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hscale.le)]
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hterm (j i : Fin 3) : affineKernelLinearContribution scale e center Ψ j i k ≤ α * U + β * V j i := by
    let P := (B.comp e.symm.toContinuousLinearMap) (basis j)
    have hp : ‖(P i : ℂ)‖ ≤ scale⁻¹ * E ^ 2 :=
      norm_affineKernelMatrixComponent_le_frame hscale hE e he hei j i
    have hcoef : ‖(scale⁻¹ ^ 2 : ℂ)‖ * ‖(P i : ℂ)‖ ≤ scale⁻¹ ^ 3 * E ^ 2 := by
      rw [hnormSq]
      calc
        _ ≤ scale⁻¹ ^ 2 * (scale⁻¹ * E ^ 2) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
        _ = _ := by ring
    change 3 * ‖(scale⁻¹ ^ 2 : ℂ)‖ * ‖(P i : ℂ)‖ * U +
      3 * ‖(scale⁻¹ : ℂ)‖ * V j i ≤ α * U + β * V j i
    rw [hnorm]
    dsimp only [α, β]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoef (show (0 : ℝ) ≤ 3 by norm_num)) hU
    nlinarith
  unfold affineKernelLinearProfile
  calc
    _ ≤ ∑ j : Fin 3, ∑ i : Fin 3, (α * U + β * V j i) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hterm j i
    _ = _ := by
      dsimp only [affineLinearUndifferentiatedProfile, affineLinearDerivativeProfile, B, α, β, U, V]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

end NavierStokes
