import PeriodicAffineLinearProfileSum

open MeasureTheory

namespace NavierStokes

private theorem affineLinear_one_le_frequency {k : WaveVector} (hk : k ≠ 0) :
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

set_option maxHeartbeats 8000000 in
/-- The first-frequency input profile has a root-independent bound when
    the low cutoff is no larger than the root scale. -/
theorem affineKernelLinearInput_le_core_energy
    {M scale E R : ℝ} (hM : 1 ≤ M) (hscale : 0 < scale) (hMscale : M ≤ scale)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hlarge : 2 * R < scale)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) :
    (5 * M) ^ 3 * ∑ k ∈ S, (affineKernelLinearProfile scale e center Ψ k) ^ 2 *
        (frequencyMagnitude k ^ 2)⁻¹ ≤
      1640250 * (E ^ 6 * (∫ y, ‖Ψ y‖ ^ 2) + E ^ 4 * R ^ 2 * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) := by
  let P := affineLinearUndifferentiatedProfile scale e center Ψ
  let Q := affineLinearDerivativeProfile scale e center Ψ
  let Z := affineKernelLinearProfile scale e center Ψ
  let U := ∫ y, ‖Ψ y‖ ^ 2
  let D := ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  let α : ℝ := 3 * scale⁻¹ ^ 3 * E ^ 2
  let β : ℝ := 3 * scale⁻¹
  let T : ℝ := E ^ 6 * U + E ^ 4 * R ^ 2 * D
  have hU : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hD : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hinv : 0 ≤ scale⁻¹ := inv_nonneg.mpr hscale.le
  have hfamilies := affineLinearProfile_families_le_core_energy hscale hE hR hlarge e hdet he hei
    center hΨ hΨc hcore S
  have hP : (∑ k ∈ S, P k ^ 2) ≤ 729 * scale ^ 3 * E ^ 2 * U := hfamilies.1
  have hQ : (∑ k ∈ S, Q k ^ 2) ≤ 729 * scale⁻¹ * E ^ 4 * R ^ 2 * D := hfamilies.2
  have hpoint (k : WaveVector) : Z k ^ 2 ≤ 2 * (α ^ 2 * P k ^ 2 + β ^ 2 * Q k ^ 2) := by
    have hz : 0 ≤ Z k := affineKernelLinearProfile_nonneg scale e center Ψ k
    have hbound : Z k ≤ α * P k + β * Q k :=
      affineKernelLinearProfile_le_families hscale hE e he hei center Ψ k
    have hs := pow_le_pow_left₀ hz hbound 2
    nlinarith [sq_nonneg (α * P k - β * Q k)]
  have hsum : (∑ k ∈ S, Z k ^ 2) ≤ 13122 * scale⁻¹ ^ 3 * T := by
    calc
      _ ≤ ∑ k ∈ S, 2 * (α ^ 2 * P k ^ 2 + β ^ 2 * Q k ^ 2) :=
        Finset.sum_le_sum fun k _ => hpoint k
      _ = 2 * (α ^ 2 * ∑ k ∈ S, P k ^ 2 + β ^ 2 * ∑ k ∈ S, Q k ^ 2) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * (α ^ 2 * (729 * scale ^ 3 * E ^ 2 * U) +
          β ^ 2 * (729 * scale⁻¹ * E ^ 4 * R ^ 2 * D)) := by
        gcongr
      _ = _ := by
        dsimp only [α, β, T]
        field_simp [hscale.ne']
        <;> ring
  have hweighted : (∑ k ∈ S, Z k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹) ≤ ∑ k ∈ S, Z k ^ 2 := by
    apply Finset.sum_le_sum
    intro k hk
    have hk0 : k ≠ 0 := fun h => hS (h ▸ hk)
    have hω : 1 ≤ frequencyMagnitude k := affineLinear_one_le_frequency hk0
    have hweight : (frequencyMagnitude k ^ 2)⁻¹ ≤ 1 :=
      (inv_le_one₀ (by positivity)).2 (by nlinarith)
    exact mul_le_of_le_one_right (sq_nonneg _) hweight
  have hratio : M / scale ≤ 1 := (div_le_one₀ hscale).2 hMscale
  have hratio0 : 0 ≤ M / scale := div_nonneg hM0 hscale.le
  have hcutoff : (5 * M) ^ 3 * scale⁻¹ ^ 3 ≤ 125 := by
    calc
      _ = 125 * (M / scale) ^ 3 := by field_simp [hscale.ne']; ring
      _ ≤ 125 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hratio0 hratio) (by norm_num)
      _ = _ := by norm_num
  calc
    _ ≤ (5 * M) ^ 3 * ∑ k ∈ S, Z k ^ 2 := mul_le_mul_of_nonneg_left hweighted (by positivity)
    _ ≤ (5 * M) ^ 3 * (13122 * scale⁻¹ ^ 3 * T) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 13122 * ((5 * M) ^ 3 * scale⁻¹ ^ 3) * T := by ring
    _ ≤ 13122 * 125 * T := by gcongr
    _ = _ := by dsimp only [T, U, D]; ring

end NavierStokes
