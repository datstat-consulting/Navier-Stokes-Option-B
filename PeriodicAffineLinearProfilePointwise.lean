import PeriodicAffineKernelSeparatedProfiles
import PeriodicAffineCoreCell

namespace NavierStokes

private theorem affineLinear_basis_norm_le_one (j : Fin 3) : ‖basis j‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases h : i = j <;> simp [basis, Pi.single_apply, h]

/-- The affine derivative component has one inverse root-scale factor. -/
theorem norm_affineKernelTestComponent_le_frame
    {scale E : ℝ} (hscale : 0 < scale) (hE : 1 ≤ E)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (Ψ : Space → Space) (j i : Fin 3) (y : Space) :
    ‖affineKernelTestComponent scale e Ψ j i y‖ ≤ scale⁻¹ * E ^ 2 * ‖fderiv ℝ Ψ y‖ := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let D := fderiv ℝ Ψ y
  let v := B (D (e.symm (basis j)))
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hB : ‖B‖ ≤ scale⁻¹ * E := by
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
    exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hscale.le)
  have hb : ‖e.symm (basis j)‖ ≤ E :=
    ((e.symm.toContinuousLinearMap.le_opNorm (basis j)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (affineLinear_basis_norm_le_one j))).trans hei
  have hv : ‖v‖ ≤ ‖B‖ * (‖D‖ * ‖e.symm (basis j)‖) :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg _))
  calc
    _ = ‖v i‖ := by simp [affineKernelTestComponent, B, D, v]
    _ ≤ ‖v‖ := norm_le_pi_norm v i
    _ ≤ (scale⁻¹ * E) * (‖D‖ * E) := by
      exact hv.trans (mul_le_mul hB (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
        (by positivity) (by positivity))
    _ = _ := by dsimp only [D]; ring

/-- The affine matrix component multiplying the undifferentiated test has
    one inverse root-scale factor. -/
theorem norm_affineKernelMatrixComponent_le_frame
    {scale E : ℝ} (hscale : 0 < scale) (hE : 1 ≤ E)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E) (j i : Fin 3) :
    ‖((((scale⁻¹ • e.toContinuousLinearMap).comp e.symm.toContinuousLinearMap) (basis j)) i : ℂ)‖ ≤
      scale⁻¹ * E ^ 2 := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let v := B (e.symm (basis j))
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hB : ‖B‖ ≤ scale⁻¹ * E := by
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
    exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hscale.le)
  have hb : ‖e.symm (basis j)‖ ≤ E :=
    ((e.symm.toContinuousLinearMap.le_opNorm (basis j)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (affineLinear_basis_norm_le_one j))).trans hei
  calc
    _ = ‖v i‖ := by simp [B, v]
    _ ≤ ‖v‖ := norm_le_pi_norm v i
    _ ≤ (scale⁻¹ * E) * E :=
      (B.le_opNorm _).trans (mul_le_mul hB hb (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- Multiplying the derivative component by an affine chart coordinate
    contributes the core radius and a second inverse scale. -/
theorem norm_affineKernelTestComponent_mul_chart_le
    {scale E R : ℝ} (hscale : 0 < scale) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E) {Ψ : Space → Space}
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) (j i h : Fin 3) (y : Space) :
    ‖affineKernelTestComponent scale e Ψ j i y *
      (((scale⁻¹ • e.toContinuousLinearMap) y) h : ℂ)‖ ≤
      scale⁻¹ ^ 2 * E ^ 2 * R * ‖fderiv ℝ Ψ y‖ := by
  by_cases hy : y ∈ tsupport Ψ
  · have hB : ‖((scale⁻¹ • e.toContinuousLinearMap) y) h‖ ≤ scale⁻¹ * R := by
      calc
        _ ≤ ‖(scale⁻¹ • e.toContinuousLinearMap) y‖ := norm_le_pi_norm _ h
        _ = scale⁻¹ * ‖e y‖ := by
          rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
          rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcore y hy) (inv_nonneg.mpr hscale.le)
    rw [norm_mul, Complex.norm_real]
    calc
      _ ≤ (scale⁻¹ * E ^ 2 * ‖fderiv ℝ Ψ y‖) * (scale⁻¹ * R) :=
        mul_le_mul (norm_affineKernelTestComponent_le_frame hscale hE e he hei Ψ j i y) hB
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have hD : fderiv ℝ Ψ y = 0 := fderiv_of_notMem_tsupport ℝ hy
    simp [affineKernelTestComponent, hD]

end NavierStokes
