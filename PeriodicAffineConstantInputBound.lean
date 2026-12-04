import PeriodicAffineOutputCoreBound

open MeasureTheory

namespace NavierStokes

private theorem affineConstant_one_le_frequency {k : WaveVector} (hk : k ≠ 0) :
    1 ≤ frequencyMagnitude k := by
  have hcoord : ∃ i : Fin 3, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  obtain ⟨i, hi⟩ := hcoord
  have hi₁ : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hω : 2 * Real.pi ≤ frequencyMagnitude k :=
    (mul_one (2 * Real.pi)).symm.trans_le
      (mul_le_mul_of_nonneg_left (hi₁.trans (wave_coordinate_le k i)) (by positivity))
  linarith [Real.pi_gt_three]

set_option maxHeartbeats 6000000 in
/-- The constant second-input profile has a root-independent bound when
    the low cutoff is at most the root scale. -/
theorem affineKernelConstantInput_le_core_derivative
    {M scale E R : ℝ} (hM : 1 ≤ M) (hscale : 0 < scale) (hMscale : M ≤ scale)
    (hE : 1 ≤ E) (hlarge : 2 * R < scale)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) :
    (2 * M) * ∑ k ∈ S,
      (‖(scale⁻¹ : ℂ)‖ * affineKernelOutputProfile scale e center Ψ k) ^ 2 *
        (frequencyMagnitude k ^ 2)⁻¹ ≤
      162 * E ^ 4 * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 := by
  let Z := affineKernelOutputProfile scale e center Ψ
  let D := ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  have hD : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hinv : 0 ≤ scale⁻¹ := inv_nonneg.mpr hscale.le
  have hcoeff : ‖(scale⁻¹ : ℂ)‖ = scale⁻¹ := by
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscale.le]
  have hsample : (∑ k ∈ S, Z k ^ 2) ≤ 81 * scale * E ^ 4 * D :=
    sum_sq_affineKernelOutputProfile_le_core_derivative hscale hE hlarge e hdet he hei center hΨ hΨc hcore S
  have hweighted : (∑ k ∈ S, (scale⁻¹ * Z k) ^ 2 * (frequencyMagnitude k ^ 2)⁻¹) ≤
      scale⁻¹ ^ 2 * ∑ k ∈ S, Z k ^ 2 := by
    calc
      _ ≤ ∑ k ∈ S, (scale⁻¹ * Z k) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        have hk0 : k ≠ 0 := fun h => hS (h ▸ hk)
        have hω : 1 ≤ frequencyMagnitude k := affineConstant_one_le_frequency hk0
        have hweight : (frequencyMagnitude k ^ 2)⁻¹ ≤ 1 :=
          (inv_le_one₀ (by positivity)).2 (by nlinarith)
        exact mul_le_of_le_one_right (sq_nonneg _) hweight
      _ = _ := by simp only [mul_pow, Finset.mul_sum]
  have hratio : M / scale ≤ 1 := (div_le_one₀ hscale).2 hMscale
  rw [hcoeff]
  calc
    _ ≤ (2 * M) * (scale⁻¹ ^ 2 * ∑ k ∈ S, Z k ^ 2) :=
      mul_le_mul_of_nonneg_left hweighted (by positivity)
    _ ≤ (2 * M) * (scale⁻¹ ^ 2 * (81 * scale * E ^ 4 * D)) := by gcongr
    _ = 162 * (M / scale) * E ^ 4 * D := by
      field_simp [hscale.ne']
      <;> ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hratio (show 0 ≤ 162 * E ^ 4 * D by positivity)
      nlinarith

end NavierStokes
