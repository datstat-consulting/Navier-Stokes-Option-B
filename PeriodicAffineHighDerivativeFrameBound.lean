import AffineOneForm

open Set

namespace NavierStokes

/-- The two affine-frame factors in a high-convection component have the
    inverse-square scaling needed for the physical-time norm. -/
theorem affineHighDerivative_frame_factor_le
    {scale E : ℝ} (hscale : 1 ≤ scale) (hE : 0 ≤ E)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E) (j i : Fin 3) :
    scale ^ 4 *
      (3 * ‖scale⁻¹ • e.symm (basis j)‖ *
        ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis i)‖) ^ 2 ≤
      (3 * ‖spatialTranspose‖ * E ^ 2) ^ 2 := by
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  have hbasis (k : Fin 3) : ‖basis k‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro l
    by_cases h : l = k <;> simp [basis, Pi.single_apply, h]
  have heval : ‖e.symm (basis j)‖ ≤ E := by
    calc
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖basis j‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ E * 1 := mul_le_mul hei (hbasis j) (norm_nonneg _) hE
      _ = E := mul_one _
  have hv : ‖scale⁻¹ • e.symm (basis j)‖ ≤ scale⁻¹ * E := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    exact mul_le_mul_of_nonneg_left heval (inv_nonneg.mpr ha.le)
  have hB : ‖scale⁻¹ • e.toContinuousLinearMap‖ ≤ scale⁻¹ * E := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr ha.le)
  have hw : ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis i)‖ ≤
      ‖spatialTranspose‖ * (scale⁻¹ * E) := by
    calc
      _ ≤ ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap)‖ * ‖basis i‖ :=
        (spatialTranspose (scale⁻¹ • e.toContinuousLinearMap)).le_opNorm _
      _ ≤ ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap)‖ * 1 :=
        mul_le_mul_of_nonneg_left (hbasis i) (norm_nonneg _)
      _ ≤ _ := by
        simpa only [mul_one] using (spatialTranspose.le_opNorm (scale⁻¹ • e.toContinuousLinearMap)).trans
          (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
  let C := 3 * ‖scale⁻¹ • e.symm (basis j)‖ *
    ‖spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) (basis i)‖
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hCbound : C ≤ (3 * ‖spatialTranspose‖ * E ^ 2) * scale⁻¹ ^ 2 := by
    calc
      _ ≤ 3 * (scale⁻¹ * E) * (‖spatialTranspose‖ * (scale⁻¹ * E)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num)) hw (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsquare := pow_le_pow_left₀ hC hCbound 2
  calc
    _ ≤ scale ^ 4 * (((3 * ‖spatialTranspose‖ * E ^ 2) * scale⁻¹ ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hsquare (by positivity)
    _ = _ := by field_simp [ha.ne']

end NavierStokes
