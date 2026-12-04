import PeriodicAffineHighLinearFamilies
import PeriodicAffineLinearProfileSum

open MeasureTheory

namespace NavierStokes

set_option maxHeartbeats 8000000 in
/-- The high second-input part of the linear affine source profile has an
    inverse-square cutoff bound, uniformly in the finite input set. -/
theorem affineKernelLinearInput_high_le_core_energy
    {M scale E R cutoff : ℝ} (hM : 0 ≤ M) (hscale : 1 ≤ scale)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hlarge : 2 * R < scale) (hcutoff : 0 < cutoff)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R)
    (S : Finset WaveVector) (hS : ∀ k ∈ S, cutoff ≤ frequencyMagnitude k) :
    let C := scale ^ 3 / cutoff ^ 2
    let α := 3 * scale⁻¹ ^ 3 * E ^ 2
    let β := 3 * scale⁻¹
    let U := ∫ y, ‖Ψ y‖ ^ 2
    let D := ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
    (5 * M) ^ 3 * ∑ k ∈ S, (affineKernelLinearProfile scale e center Ψ k) ^ 2 *
        (frequencyMagnitude k ^ 2)⁻¹ ≤
      (5 * M) ^ 3 * (2 * (α ^ 2 * (729 * C * E ^ 2 * U) +
        β ^ 2 * (729 * C * (scale⁻¹ ^ 2 * E ^ 2 * R) ^ 2 * D))) := by
  intro C α β U D
  let P := affineLinearUndifferentiatedProfile scale e center Ψ
  let Q := affineLinearDerivativeProfile scale e center Ψ
  let Z := affineKernelLinearProfile scale e center Ψ
  let w (k : WaveVector) := (frequencyMagnitude k ^ 2)⁻¹
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  have hw (k : WaveVector) : 0 ≤ w k := inv_nonneg.mpr (sq_nonneg _)
  have hfamilies := affineLinearProfile_high_weighted_families_le_core_energy hscale hE hR hlarge hcutoff
    e hdet he hei center hΨ hΨc hcore S hS
  have hP : (∑ k ∈ S, P k ^ 2 * w k) ≤ 729 * C * E ^ 2 * U := hfamilies.1
  have hQ : (∑ k ∈ S, Q k ^ 2 * w k) ≤ 729 * C * (scale⁻¹ ^ 2 * E ^ 2 * R) ^ 2 * D := hfamilies.2
  have hpoint (k : WaveVector) : Z k ^ 2 ≤ 2 * (α ^ 2 * P k ^ 2 + β ^ 2 * Q k ^ 2) := by
    have hz : 0 ≤ Z k := affineKernelLinearProfile_nonneg scale e center Ψ k
    have hbound : Z k ≤ α * P k + β * Q k :=
      affineKernelLinearProfile_le_families ha hE e he hei center Ψ k
    have hs := pow_le_pow_left₀ hz hbound 2
    nlinarith [sq_nonneg (α * P k - β * Q k)]
  have hsum : (∑ k ∈ S, Z k ^ 2 * w k) ≤
      2 * (α ^ 2 * (729 * C * E ^ 2 * U) +
        β ^ 2 * (729 * C * (scale⁻¹ ^ 2 * E ^ 2 * R) ^ 2 * D)) := by
    calc
      _ ≤ ∑ k ∈ S, 2 * (α ^ 2 * (P k ^ 2 * w k) + β ^ 2 * (Q k ^ 2 * w k)) := by
        apply Finset.sum_le_sum
        intro k hk
        have h := mul_le_mul_of_nonneg_right (hpoint k) (hw k)
        nlinarith
      _ = 2 * (α ^ 2 * ∑ k ∈ S, P k ^ 2 * w k + β ^ 2 * ∑ k ∈ S, Q k ^ 2 * w k) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by gcongr
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end NavierStokes
