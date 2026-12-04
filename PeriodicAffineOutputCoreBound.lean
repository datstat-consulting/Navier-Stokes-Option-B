import PeriodicAffineOutputProfileSampling
import PeriodicAffineCoreCell

open MeasureTheory Set

namespace NavierStokes

private theorem affineOutput_basis_norm_le_one (j : Fin 3) : ‖basis j‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases h : i = j <;> simp [basis, Pi.single_apply, h]

set_option maxHeartbeats 6000000 in
/-- The output-frequency profile is controlled by the chart test's
    derivative energy once the affine core fits in a physical cell. -/
theorem sum_sq_affineKernelOutputProfile_le_core_derivative
    {scale E R : ℝ} (hscale : 0 < scale) (hE : 1 ≤ E) (hlarge : 2 * R < scale)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) (K : Finset WaveVector) :
    (∑ k ∈ K, affineKernelOutputProfile scale e center Ψ k ^ 2) ≤
      81 * scale * E ^ 4 * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let D (y : Space) := fderiv ℝ Ψ y
  let corner : Space := fun i => center i - 1 / 2
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hB : ‖B‖ ≤ scale⁻¹ * E := by
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
    exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hscale.le)
  have hb (j : Fin 3) : ‖e.symm (basis j)‖ ≤ E :=
    ((e.symm.toContinuousLinearMap.le_opNorm (basis j)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (affineOutput_basis_norm_le_one j))).trans hei
  have hpoint (j i : Fin 3) (y : Space) : ‖affineKernelTestComponent scale e Ψ j i y‖ ≤
      scale⁻¹ * E ^ 2 * ‖D y‖ := by
    let v := B (D y (e.symm (basis j)))
    have hv : ‖v‖ ≤ ‖B‖ * (‖D y‖ * ‖e.symm (basis j)‖) :=
      (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((D y).le_opNorm _) (norm_nonneg _))
    calc
      _ = ‖v i‖ := by simp [affineKernelTestComponent, B, D, v]
      _ ≤ ‖v‖ := norm_le_pi_norm v i
      _ ≤ (scale⁻¹ * E) * (‖D y‖ * E) := by
        exact hv.trans (mul_le_mul hB (mul_le_mul_of_nonneg_left (hb j) (norm_nonneg _))
          (by positivity) (by positivity))
      _ = _ := by ring
  have hDcont : Continuous D := hΨ.continuous_fderiv one_ne_zero
  have hDcompact : HasCompactSupport D := hΨc.fderiv (𝕜 := ℝ)
  have hDint : Integrable (fun y => ‖D y‖ ^ 2) := by
    apply (hDcont.norm.pow 2).integrable_of_hasCompactSupport
    apply hDcompact.mono'
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hQint (j i : Fin 3) : Integrable (fun y => ‖affineKernelTestComponent scale e Ψ j i y‖ ^ 2) := by
    have hQ : Continuous (affineKernelTestComponent scale e Ψ j i) := by
      change Continuous (fun y => ((((B.comp (D y)).comp e.symm.toContinuousLinearMap) (basis j) i : ℝ) : ℂ))
      exact Complex.continuous_ofReal.comp ((continuous_apply i).comp
        (B.continuous.comp (hDcont.clm_apply continuous_const)))
    have hQs : tsupport (affineKernelTestComponent scale e Ψ j i) ⊆ tsupport Ψ := by
      apply closure_minimal _ (isClosed_tsupport Ψ)
      intro y hy
      by_contra hn
      apply hy
      simp [affineKernelTestComponent, fderiv_of_notMem_tsupport ℝ hn]
    have hQc : HasCompactSupport (affineKernelTestComponent scale e Ψ j i) :=
      hΨc.of_isClosed_subset (isClosed_tsupport _) hQs
    apply (hQ.norm.pow 2).integrable_of_hasCompactSupport
    apply hQc.mono'
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hQbound (j i : Fin 3) :
      (∫ y, ‖affineKernelTestComponent scale e Ψ j i y‖ ^ 2) ≤
        (scale⁻¹ ^ 2 * E ^ 4) * ∫ y, ‖D y‖ ^ 2 := by
    calc
      _ ≤ ∫ y, (scale⁻¹ ^ 2 * E ^ 4) * ‖D y‖ ^ 2 := by
        apply integral_mono (hQint j i) (hDint.const_mul _)
        intro y
        have hs := pow_le_pow_left₀ (norm_nonneg _) (hpoint j i y) 2
        nlinarith
      _ = _ := integral_const_mul _ _
  have hsupport : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} :=
    tsupport_subset_affine_unitCell_of_core hscale hlarge e center hcore
  have hsample := sum_sq_affineKernelOutputProfile_le hscale e hdet center corner hΨ hsupport K
  calc
    _ ≤ 9 * ∑ j : Fin 3, ∑ i : Fin 3,
        (scale ^ 3 * ∫ y, ‖affineKernelTestComponent scale e Ψ j i y‖ ^ 2) := hsample
    _ ≤ 9 * ∑ _j : Fin 3, ∑ _i : Fin 3,
        (scale ^ 3 * ((scale⁻¹ ^ 2 * E ^ 4) * ∫ y, ‖D y‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hQbound j i) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [D]
      field_simp [hscale.ne']
      <;> ring

end NavierStokes
