import PeriodicAffineLinearProfileSum
import PeriodicAffineWeightedLinearFamilies

open MeasureTheory

namespace NavierStokes

set_option maxHeartbeats 8000000 in
/-- The linear-input source contribution has the inverse-square root
    decay required by parabolic time rescaling. -/
theorem affineKernelLinearInput_le_weighted_core_energy
    {M scale E R : ℝ} (hM : 1 ≤ M) (hscale : 1 ≤ scale) (hMscale : M ≤ scale)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hlarge : 2 * R < scale)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) (S : Finset WaveVector) :
    (5 * M) ^ 3 * ∑ k ∈ S, (affineKernelLinearProfile scale e center Ψ k) ^ 2 *
        (frequencyMagnitude k ^ 2)⁻¹ ≤
      1640250 * scale⁻¹ ^ 2 *
        (E ^ 6 * (2 * (∫ y, ‖Ψ y‖) ^ 2 + ∫ y, ‖Ψ y‖ ^ 2) +
         E ^ 4 * R ^ 2 * (2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2)) := by
  let P := affineLinearUndifferentiatedProfile scale e center Ψ
  let Q := affineLinearDerivativeProfile scale e center Ψ
  let Z := affineKernelLinearProfile scale e center Ψ
  let w (k : WaveVector) := (frequencyMagnitude k ^ 2)⁻¹
  let U := 2 * (∫ y, ‖Ψ y‖) ^ 2 + ∫ y, ‖Ψ y‖ ^ 2
  let D := 2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  let α : ℝ := 3 * scale⁻¹ ^ 3 * E ^ 2
  let β : ℝ := 3 * scale⁻¹
  let T : ℝ := E ^ 6 * U + E ^ 4 * R ^ 2 * D
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  have hU : 0 ≤ U := add_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hD : 0 ≤ D := add_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hw (k : WaveVector) : 0 ≤ w k := inv_nonneg.mpr (sq_nonneg _)
  have hfamilies := affineLinearProfile_weighted_families_le_core_energy hscale hE hR hlarge e hdet he hei
    center hΨ hΨc hcore S
  have hP : (∑ k ∈ S, P k ^ 2 * w k) ≤ 729 * scale * E ^ 2 * U := hfamilies.1
  have hQ : (∑ k ∈ S, Q k ^ 2 * w k) ≤ 729 * scale⁻¹ ^ 3 * E ^ 4 * R ^ 2 * D := hfamilies.2
  have hpoint (k : WaveVector) : Z k ^ 2 ≤ 2 * (α ^ 2 * P k ^ 2 + β ^ 2 * Q k ^ 2) := by
    have hz : 0 ≤ Z k := affineKernelLinearProfile_nonneg scale e center Ψ k
    have hbound : Z k ≤ α * P k + β * Q k :=
      affineKernelLinearProfile_le_families ha hE e he hei center Ψ k
    have hs := pow_le_pow_left₀ hz hbound 2
    nlinarith [sq_nonneg (α * P k - β * Q k)]
  have hsum : (∑ k ∈ S, Z k ^ 2 * w k) ≤ 13122 * scale⁻¹ ^ 5 * T := by
    calc
      _ ≤ ∑ k ∈ S, 2 * (α ^ 2 * (P k ^ 2 * w k) + β ^ 2 * (Q k ^ 2 * w k)) := by
        apply Finset.sum_le_sum
        intro k hk
        have h := mul_le_mul_of_nonneg_right (hpoint k) (hw k)
        nlinarith
      _ = 2 * (α ^ 2 * ∑ k ∈ S, P k ^ 2 * w k + β ^ 2 * ∑ k ∈ S, Q k ^ 2 * w k) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * (α ^ 2 * (729 * scale * E ^ 2 * U) +
          β ^ 2 * (729 * scale⁻¹ ^ 3 * E ^ 4 * R ^ 2 * D)) := by gcongr
      _ = _ := by
        dsimp only [α, β, T]
        field_simp [ha.ne']
        <;> ring
  have hratio : M / scale ≤ 1 := (div_le_one₀ ha).2 hMscale
  have hratio0 : 0 ≤ M / scale := div_nonneg hM0 ha.le
  have hcutoff : (5 * M) ^ 3 * scale⁻¹ ^ 5 ≤ 125 * scale⁻¹ ^ 2 := by
    calc
      _ = (125 * (M / scale) ^ 3) * scale⁻¹ ^ 2 := by field_simp [ha.ne'] <;> ring
      _ ≤ (125 * 1) * scale⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_one₀ hratio0 hratio) (by norm_num))
          (sq_nonneg _)
      _ = _ := by norm_num
  calc
    _ ≤ (5 * M) ^ 3 * (13122 * scale⁻¹ ^ 5 * T) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 13122 * ((5 * M) ^ 3 * scale⁻¹ ^ 5) * T := by ring
    _ ≤ 13122 * (125 * scale⁻¹ ^ 2) * T := by gcongr
    _ = _ := by dsimp only [T, U, D]; ring

end NavierStokes
