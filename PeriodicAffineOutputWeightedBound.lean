import PeriodicAffineOutputCoreBound

open MeasureTheory

namespace NavierStokes

private theorem one_le_frequencyMagnitude_of_ne_zero {k : WaveVector} (hk : k ≠ 0) :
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
/-- Both the zero-output and weighted nonzero-output profiles have a
    root-independent bound in terms of chart derivative energy. -/
theorem affineKernelOutputProfile_weighted_le_core_derivative
    {scale E R : ℝ} (hscale : 1 ≤ scale) (hE : 1 ≤ E) (hlarge : 2 * R < scale)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R)
    (O : Finset WaveVector) (hO : (0 : WaveVector) ∉ O) :
    scale⁻¹ ^ 2 * ((affineKernelOutputProfile scale e center Ψ 0) ^ 2 +
      ∑ k ∈ O, (affineKernelOutputProfile scale e center Ψ k) ^ 2 / frequencyMagnitude k) ≤
      162 * E ^ 4 * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 := by
  let Z := affineKernelOutputProfile scale e center Ψ
  let K := insert 0 O
  let D := ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  let U := ∑ k ∈ K, Z k ^ 2
  have hscale0 : 0 < scale := zero_lt_one.trans_le hscale
  have hD : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have hU : U ≤ 81 * scale * E ^ 4 * D :=
    sum_sq_affineKernelOutputProfile_le_core_derivative hscale0 hE hlarge e hdet he hei center hΨ hΨc hcore K
  have hzero : Z 0 ^ 2 ≤ U := by
    apply Finset.single_le_sum (s := K) (f := fun k => Z k ^ 2) _ (by simp [K])
    intro k _
    exact sq_nonneg _
  have hweighted : (∑ k ∈ O, Z k ^ 2 / frequencyMagnitude k) ≤ U := by
    calc
      _ ≤ ∑ k ∈ O, Z k ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        have hk0 : k ≠ 0 := fun h => hO (h ▸ hk)
        exact div_le_self (sq_nonneg _) (one_le_frequencyMagnitude_of_ne_zero hk0)
      _ ≤ U := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) (fun k _ _ => sq_nonneg _)
  have hinv : scale⁻¹ ≤ 1 := (inv_le_one₀ hscale0).2 hscale
  calc
    _ ≤ scale⁻¹ ^ 2 * (2 * U) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith
    _ ≤ scale⁻¹ ^ 2 * (2 * (81 * scale * E ^ 4 * D)) := by
      gcongr
    _ = 162 * scale⁻¹ * E ^ 4 * D := by
      field_simp [hscale0.ne']
      <;> ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hinv (show 0 ≤ 162 * E ^ 4 * D by positivity)
      nlinarith

end NavierStokes
