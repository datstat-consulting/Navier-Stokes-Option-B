import PeriodicAffineWeightedOutputProfiles

open MeasureTheory

namespace NavierStokes

set_option maxHeartbeats 5000000 in
/-- Restricting output frequencies to a ball gains its radius divided by
    the root scale in the inverse-frequency profile sum. -/
theorem affineKernelOutputProfile_le_low_output_energy
    {scale E R K : ℝ} (hscale : 1 ≤ scale) (hE : 1 ≤ E) (hlarge : 2 * R < scale)
    (hK : 0 ≤ K) (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) (O : Finset WaveVector)
    (hO : (0 : WaveVector) ∉ O) (hfreq : ∀ k ∈ O, frequencyMagnitude k ≤ K) :
    (∑ k ∈ O, (affineKernelOutputProfile scale e center Ψ k) ^ 2 / frequencyMagnitude k) ≤
      81 * (K / scale) * E ^ 4 *
        (2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) := by
  let Z := affineKernelOutputProfile scale e center Ψ
  let D := 2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  have hweighted := (affineKernelOutputProfile_le_weighted_core_energy hscale hE hlarge e hdet he hei
    center hΨ hΨc hcore O O hO).2.1
  change (∑ k ∈ O, Z k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹) ≤ 81 * scale⁻¹ * E ^ 4 * D at hweighted
  calc
    _ ≤ ∑ k ∈ O, K * (Z k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk0 : k ≠ 0 := fun h => hO (h ▸ hk)
      have hf : 0 < frequencyMagnitude k := mul_pos (by positivity) (Real.sqrt_pos.mpr (waveLengthSq_pos hk0))
      have hinv : (frequencyMagnitude k)⁻¹ ≤ K * (frequencyMagnitude k ^ 2)⁻¹ := by
        field_simp [hf.ne']
        nlinarith [hfreq k hk]
      have h := mul_le_mul_of_nonneg_left hinv (sq_nonneg (Z k))
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
    _ = K * ∑ k ∈ O, Z k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ K * (81 * scale⁻¹ * E ^ 4 * D) := mul_le_mul_of_nonneg_left hweighted hK
    _ = _ := by dsimp only [D]; rw [div_eq_mul_inv]; ring

end NavierStokes
