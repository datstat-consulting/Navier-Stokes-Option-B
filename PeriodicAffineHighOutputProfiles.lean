import PeriodicAffineHighFourierSampling
import PeriodicAffineWeightedOutputProfiles

open MeasureTheory Set

namespace NavierStokes

/-- Above a positive cutoff, inverse-frequency sampling gains one power
    of that cutoff relative to the unweighted affine sampling estimate. -/
theorem sum_inv_frequency_affineScalarFourierTest_high_le
    {scale cutoff : ℝ} (hscale : 0 < scale) (hcutoff : 0 < cutoff)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Finset WaveVector) (hK : ∀ k ∈ K, cutoff ≤ frequencyMagnitude k) :
    (∑ k ∈ K, ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ ^ 2 *
      (frequencyMagnitude k)⁻¹) ≤
      (scale ^ 3 / cutoff) * ∫ y, ‖F y‖ ^ 2 := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let c (k : WaveVector) := ‖affineScalarFourierTest B center F k‖ ^ 2
  have hsample : (∑ k ∈ K, c k) ≤ scale ^ 3 * ∫ y, ‖F y‖ ^ 2 :=
    sum_sq_affineScalarFourierTest_le hscale e hdet center corner hF hsupport K
  have hweight (k : WaveVector) (hk : k ∈ K) :
      (frequencyMagnitude k)⁻¹ ≤ cutoff⁻¹ :=
    (inv_le_inv₀ (hcutoff.trans_le (hK k hk)) hcutoff).2 (hK k hk)
  calc
    _ ≤ ∑ k ∈ K, c k * cutoff⁻¹ :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hweight k hk) (sq_nonneg _)
    _ = cutoff⁻¹ * ∑ k ∈ K, c k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ cutoff⁻¹ * (scale ^ 3 * ∫ y, ‖F y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsample (le_of_lt (inv_pos.mpr hcutoff))
    _ = _ := by rw [div_eq_mul_inv]; ring

set_option maxHeartbeats 8000000 in
/-- The output profile above a cutoff has an inverse-cutoff gain with a
    constant independent of the number of sampled Fourier modes. -/
theorem affineKernelOutputProfile_high_le_core_energy
    {scale E R cutoff : ℝ} (hscale : 1 ≤ scale) (hE : 1 ≤ E) (hlarge : 2 * R < scale)
    (hcutoff : 0 < cutoff) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) (O : Finset WaveVector)
    (hO : ∀ k ∈ O, cutoff ≤ frequencyMagnitude k) :
    (∑ k ∈ O, (affineKernelOutputProfile scale e center Ψ k) ^ 2 / frequencyMagnitude k) ≤
      81 * (scale / cutoff) * E ^ 4 *
        (2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let D (y : Space) := fderiv ℝ Ψ y
  let corner : Space := fun i => center i - 1 / 2
  let F (j i : Fin 3) := affineKernelTestComponent scale e Ψ j i
  let g (y : Space) : ℝ := scale⁻¹ * E ^ 2 * ‖D y‖
  let C := scale ^ 3 / cutoff
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD : Continuous D := hΨ.continuous_fderiv one_ne_zero
  have hcell : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} :=
    tsupport_subset_affine_unitCell_of_core ha hlarge e center hcore
  have hFs (j i : Fin 3) : tsupport (F j i) ⊆ tsupport Ψ := by
    apply closure_minimal _ (isClosed_tsupport Ψ)
    intro y hy
    by_contra hn
    apply hy
    simp [F, affineKernelTestComponent, fderiv_of_notMem_tsupport ℝ hn]
  have hFcont (j i : Fin 3) : Continuous (F j i) := by
    change Continuous (fun y => ((((B.comp (D y)).comp e.symm.toContinuousLinearMap) (basis j) i : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp ((continuous_apply i).comp
      (B.continuous.comp (hD.clm_apply continuous_const)))
  have hFc (j i : Fin 3) : HasCompactSupport (F j i) :=
    hΨc.of_isClosed_subset (isClosed_tsupport _) (hFs j i)
  have hgcont : Continuous g := continuous_const.mul hD.norm
  have hgc : HasCompactSupport g := by
    apply (hΨc.fderiv (𝕜 := ℝ)).mono'
    intro y hy
    by_contra hn
    exact hy (by simp [g, D, image_eq_zero_of_notMem_tsupport hn])
  have hpoint (j i : Fin 3) (y : Space) : ‖F j i y‖ ≤ g y :=
    norm_affineKernelTestComponent_le_frame ha hE e he hei Ψ j i y
  have hsample (j i : Fin 3) : (∑ k ∈ O, ‖affineScalarFourierTest B center (F j i) k‖ ^ 2 *
      (frequencyMagnitude k)⁻¹) ≤ C *
        (2 * (∫ y, ‖F j i y‖) ^ 2 + ∫ y, ‖F j i y‖ ^ 2) := by
    have h := sum_inv_frequency_affineScalarFourierTest_high_le ha hcutoff e hdet center corner
      (hFcont j i) ((hFs j i).trans hcell) O hO
    change (∑ k ∈ O, ‖affineScalarFourierTest B center (F j i) k‖ ^ 2 *
      (frequencyMagnitude k)⁻¹) ≤ C * ∫ y, ‖F j i y‖ ^ 2 at h
    exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (∫ y, ‖F j i y‖)]) hC)
  have hfirst := sum_affineDoubleProfile_le_weighted_majorant B center F g
    (fun k => (frequencyMagnitude k)⁻¹) C O hFcont hFc hgcont hgc
    (fun k _ => inv_nonneg.mpr (frequencyMagnitude_nonneg k)) hC hpoint hsample
  have hg₁ : (∫ y, g y) = (scale⁻¹ * E ^ 2) * ∫ y, ‖D y‖ := integral_const_mul _ _
  have hg₂ : (∫ y, g y ^ 2) = (scale⁻¹ * E ^ 2) ^ 2 * ∫ y, ‖D y‖ ^ 2 := by
    dsimp only [g]
    simp_rw [mul_pow]
    rw [integral_const_mul]
  calc
    _ = ∑ k ∈ O, (∑ j : Fin 3, ∑ i : Fin 3, ‖affineScalarFourierTest B center (F j i) k‖) ^ 2 *
        (frequencyMagnitude k)⁻¹ := by simp only [affineKernelOutputProfile, div_eq_mul_inv]; rfl
    _ ≤ 81 * C * (2 * (∫ y, g y) ^ 2 + ∫ y, g y ^ 2) := hfirst
    _ = _ := by
      rw [hg₁, hg₂]
      dsimp only [C, D]
      field_simp [ha.ne', hcutoff.ne']
      <;> ring

end NavierStokes
