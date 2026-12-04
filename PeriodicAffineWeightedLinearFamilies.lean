import PeriodicAffineWeightedTripleMajorant
import PeriodicAffineLinearProfilePointwise

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 8000000 in
/-- Inverse-square weighted sampling for both families in the linear
    affine input profile, with the scale factors kept explicit. -/
theorem affineLinearProfile_weighted_families_le_core_energy
    {scale E R : ℝ} (hscale : 1 ≤ scale) (hE : 1 ≤ E) (hR : 0 ≤ R) (hlarge : 2 * R < scale)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) (K : Finset WaveVector) :
    let B := scale⁻¹ • e.toContinuousLinearMap
    (∑ k ∈ K, (∑ _j : Fin 3, ∑ _i : Fin 3, ∑ h : Fin 3,
      ‖affineScalarFourierTest B center (fun y => (e (Ψ y) h : ℂ)) k‖) ^ 2 *
        (frequencyMagnitude k ^ 2)⁻¹) ≤
      729 * scale * E ^ 2 * (2 * (∫ y, ‖Ψ y‖) ^ 2 + ∫ y, ‖Ψ y‖ ^ 2) ∧
    (∑ k ∈ K, (∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3,
      ‖affineScalarFourierTest B center (fun y => affineKernelTestComponent scale e Ψ j i y * (B y h : ℂ)) k‖) ^ 2 *
        (frequencyMagnitude k ^ 2)⁻¹) ≤
      729 * scale⁻¹ ^ 3 * E ^ 4 * R ^ 2 *
        (2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) := by
  dsimp only
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let D (y : Space) := fderiv ℝ Ψ y
  let corner : Space := fun i => center i - 1 / 2
  let F (_j _i h : Fin 3) (y : Space) : ℂ := (e (Ψ y) h : ℂ)
  let G (j i h : Fin 3) (y : Space) : ℂ := affineKernelTestComponent scale e Ψ j i y * (B y h : ℂ)
  let f (y : Space) : ℝ := E * ‖Ψ y‖
  let g (y : Space) : ℝ := scale⁻¹ ^ 2 * E ^ 2 * R * ‖D y‖
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hD : Continuous D := hΨ.continuous_fderiv one_ne_zero
  have hcell : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} :=
    tsupport_subset_affine_unitCell_of_core ha hlarge e center hcore
  have hFs (j i h : Fin 3) : tsupport (F j i h) ⊆ tsupport Ψ := by
    apply closure_minimal _ (isClosed_tsupport Ψ)
    intro y hy
    by_contra hn
    apply hy
    simp [F, image_eq_zero_of_notMem_tsupport hn]
  have hGs (j i h : Fin 3) : tsupport (G j i h) ⊆ tsupport Ψ := by
    apply closure_minimal _ (isClosed_tsupport Ψ)
    intro y hy
    by_contra hn
    apply hy
    simp [G, affineKernelTestComponent, fderiv_of_notMem_tsupport ℝ hn]
  have hFcont (j i h : Fin 3) : Continuous (F j i h) :=
    Complex.continuous_ofReal.comp ((continuous_apply h).comp (e.continuous.comp hΨ.continuous))
  have hGcont (j i h : Fin 3) : Continuous (G j i h) := by
    have hQ : Continuous (affineKernelTestComponent scale e Ψ j i) := by
      change Continuous (fun y => ((((B.comp (D y)).comp e.symm.toContinuousLinearMap) (basis j) i : ℝ) : ℂ))
      exact Complex.continuous_ofReal.comp ((continuous_apply i).comp
        (B.continuous.comp (hD.clm_apply continuous_const)))
    exact hQ.mul (Complex.continuous_ofReal.comp ((continuous_apply h).comp B.continuous))
  have hFc (j i h : Fin 3) : HasCompactSupport (F j i h) :=
    hΨc.of_isClosed_subset (isClosed_tsupport _) (hFs j i h)
  have hGc (j i h : Fin 3) : HasCompactSupport (G j i h) :=
    hΨc.of_isClosed_subset (isClosed_tsupport _) (hGs j i h)
  have hfcont : Continuous f := continuous_const.mul hΨ.continuous.norm
  have hgcont : Continuous g := continuous_const.mul hD.norm
  have hfc : HasCompactSupport f := by
    apply hΨc.mono'
    intro y hy
    by_contra hn
    exact hy (by simp [f, image_eq_zero_of_notMem_tsupport hn])
  have hgc : HasCompactSupport g := by
    apply (hΨc.fderiv (𝕜 := ℝ)).mono'
    intro y hy
    by_contra hn
    exact hy (by simp [g, D, image_eq_zero_of_notMem_tsupport hn])
  have hFpoint (j i h : Fin 3) (y : Space) : ‖F j i h y‖ ≤ f y := by
    change ‖(e (Ψ y) h : ℂ)‖ ≤ E * ‖Ψ y‖
    rw [Complex.norm_real]
    exact (norm_le_pi_norm (e (Ψ y)) h).trans
      ((e.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
  have hGpoint (j i h : Fin 3) (y : Space) : ‖G j i h y‖ ≤ g y :=
    norm_affineKernelTestComponent_mul_chart_le ha hE hR e he hei hcore j i h y
  have hFbound := sum_inv_frequency_sq_affineTripleProfile_le_majorant hscale e hdet center corner F f hFcont hFc hfcont hfc
    (fun j i h => (hFs j i h).trans hcell) hFpoint K
  have hGbound := sum_inv_frequency_sq_affineTripleProfile_le_majorant hscale e hdet center corner G g hGcont hGc hgcont hgc
    (fun j i h => (hGs j i h).trans hcell) hGpoint K
  have hf₁ : (∫ y, f y) = E * ∫ y, ‖Ψ y‖ := integral_const_mul _ _
  have hf₂ : (∫ y, f y ^ 2) = E ^ 2 * ∫ y, ‖Ψ y‖ ^ 2 := by
    dsimp only [f]
    simp_rw [mul_pow]
    rw [integral_const_mul]
  have hg₁ : (∫ y, g y) = (scale⁻¹ ^ 2 * E ^ 2 * R) * ∫ y, ‖D y‖ := integral_const_mul _ _
  have hg₂ : (∫ y, g y ^ 2) = (scale⁻¹ ^ 2 * E ^ 2 * R) ^ 2 * ∫ y, ‖D y‖ ^ 2 := by
    dsimp only [g]
    simp_rw [mul_pow]
    rw [integral_const_mul]
  constructor
  · refine hFbound.trans_eq ?_
    rw [hf₁, hf₂]
    ring
  · refine hGbound.trans_eq ?_
    rw [hg₁, hg₂]
    dsimp only [D]
    field_simp [ha.ne']
    <;> ring

end NavierStokes
