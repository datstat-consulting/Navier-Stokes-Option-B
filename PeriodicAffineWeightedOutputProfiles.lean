import PeriodicAffineWeightedDoubleMajorant
import PeriodicAffineLinearProfilePointwise
import PeriodicAffineKernelMixedProfile

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 8000000 in
/-- The output profile has sharp inverse-frequency and inverse-square
    sampling bounds, together with a separate bound at zero output. -/
theorem affineKernelOutputProfile_le_weighted_core_energy
    {scale E R : ℝ} (hscale : 1 ≤ scale) (hE : 1 ≤ E) (hlarge : 2 * R < scale)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R)
    (O S : Finset WaveVector) (hO : (0 : WaveVector) ∉ O) :
    (∑ k ∈ O, (affineKernelOutputProfile scale e center Ψ k) ^ 2 / frequencyMagnitude k) ≤
      81 * E ^ 4 * (2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) ∧
    (∑ k ∈ S, (affineKernelOutputProfile scale e center Ψ k) ^ 2 * (frequencyMagnitude k ^ 2)⁻¹) ≤
      81 * scale⁻¹ * E ^ 4 * (2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) ∧
    (affineKernelOutputProfile scale e center Ψ 0) ^ 2 ≤
      81 * scale⁻¹ ^ 2 * E ^ 4 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  let D (y : Space) := fderiv ℝ Ψ y
  let corner : Space := fun i => center i - 1 / 2
  let F (j i : Fin 3) := affineKernelTestComponent scale e Ψ j i
  let g (y : Space) : ℝ := scale⁻¹ * E ^ 2 * ‖D y‖
  have ha : 0 < scale := zero_lt_one.trans_le hscale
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
  have hsample₁ (j i : Fin 3) : (∑ k ∈ O, ‖affineScalarFourierTest B center (F j i) k‖ ^ 2 *
      (frequencyMagnitude k)⁻¹) ≤ scale ^ 2 *
        (2 * (∫ y, ‖F j i y‖) ^ 2 + ∫ y, ‖F j i y‖ ^ 2) := by
    have h := sum_inv_frequency_affineScalarFourierTest_le hscale e hdet center corner
      (hFcont j i) ((hFs j i).trans hcell) O hO
    simp only [div_eq_mul_inv] at h
    convert h using 1 <;> ring
  have hsample₂ (j i : Fin 3) : (∑ k ∈ S, ‖affineScalarFourierTest B center (F j i) k‖ ^ 2 *
      (frequencyMagnitude k ^ 2)⁻¹) ≤ scale *
        (2 * (∫ y, ‖F j i y‖) ^ 2 + ∫ y, ‖F j i y‖ ^ 2) := by
    have h := sum_inv_frequency_sq_affineScalarFourierTest_le hscale e hdet center corner
      (hFcont j i) ((hFs j i).trans hcell) S
    convert h using 1 <;> ring
  have hfirst := sum_affineDoubleProfile_le_weighted_majorant B center F g
    (fun k => (frequencyMagnitude k)⁻¹) (scale ^ 2) O hFcont hFc hgcont hgc
    (fun k _ => inv_nonneg.mpr (frequencyMagnitude_nonneg k)) (sq_nonneg _) hpoint hsample₁
  have hsecond := sum_affineDoubleProfile_le_weighted_majorant B center F g
    (fun k => (frequencyMagnitude k ^ 2)⁻¹) scale S hFcont hFc hgcont hgc
    (fun k _ => inv_nonneg.mpr (sq_nonneg _)) ha.le hpoint hsample₂
  have hg₁ : (∫ y, g y) = (scale⁻¹ * E ^ 2) * ∫ y, ‖D y‖ := integral_const_mul _ _
  have hg₂ : (∫ y, g y ^ 2) = (scale⁻¹ * E ^ 2) ^ 2 * ∫ y, ‖D y‖ ^ 2 := by
    dsimp only [g]
    simp_rw [mul_pow]
    rw [integral_const_mul]
  have hzero (j i : Fin 3) : ‖affineScalarFourierTest B center (F j i) 0‖ ≤ ∫ y, g y := by
    have hnorm : ‖affineScalarFourierTest B center (F j i) 0‖ ≤ ∫ y, ‖F j i y‖ := by
      change ‖∫ y, F j i y * modeCharacter 0 (B y + center)‖ ≤ ∫ y, ‖F j i y‖
      calc
        _ ≤ ∫ y, ‖F j i y * modeCharacter 0 (B y + center)‖ := norm_integral_le_integral_norm _
        _ = _ := by simp only [norm_mul, norm_modeCharacter, mul_one]
    exact hnorm.trans (integral_mono ((hFcont j i).integrable_of_hasCompactSupport (hFc j i)).norm
      (hgcont.integrable_of_hasCompactSupport hgc) (hpoint j i))
  have hZzero : affineKernelOutputProfile scale e center Ψ 0 ≤ 9 * ∫ y, g y := by
    unfold affineKernelOutputProfile
    calc
      _ ≤ ∑ _j : Fin 3, ∑ _i : Fin 3, ∫ y, g y :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hzero j i
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hZzeroSq := pow_le_pow_left₀ (affineKernelOutputProfile_nonneg scale e center Ψ 0) hZzero 2
  constructor
  · calc
      _ = ∑ k ∈ O, (∑ j : Fin 3, ∑ i : Fin 3, ‖affineScalarFourierTest B center (F j i) k‖) ^ 2 *
          (frequencyMagnitude k)⁻¹ := by
        simp only [affineKernelOutputProfile, div_eq_mul_inv]
        rfl
      _ ≤ 81 * scale ^ 2 * (2 * (∫ y, g y) ^ 2 + ∫ y, g y ^ 2) := hfirst
      _ = _ := by rw [hg₁, hg₂]; dsimp only [D]; field_simp [ha.ne'] <;> ring
  constructor
  · calc
      _ ≤ 81 * scale * (2 * (∫ y, g y) ^ 2 + ∫ y, g y ^ 2) := hsecond
      _ = _ := by rw [hg₁, hg₂]; dsimp only [D]; field_simp [ha.ne'] <;> ring
  · calc
      _ ≤ (9 * ∫ y, g y) ^ 2 := hZzeroSq
      _ = _ := by rw [hg₁]; dsimp only [D]; ring

end NavierStokes
