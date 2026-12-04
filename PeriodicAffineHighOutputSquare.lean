import PeriodicAffineHighOutputProfiles

open MeasureTheory

namespace NavierStokes

/-- Above the cutoff, the inverse-square output profile gains a second
    inverse power of the cutoff. -/
theorem affineKernelOutputProfile_high_sq_le_core_energy
    {scale E R cutoff : ℝ} (hscale : 1 ≤ scale) (hE : 1 ≤ E) (hlarge : 2 * R < scale)
    (hcutoff : 0 < cutoff) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) (O : Finset WaveVector)
    (hO : ∀ k ∈ O, cutoff ≤ frequencyMagnitude k) :
    (∑ k ∈ O, (affineKernelOutputProfile scale e center Ψ k) ^ 2 * (frequencyMagnitude k ^ 2)⁻¹) ≤
      81 * (scale / cutoff ^ 2) * E ^ 4 *
        (2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) := by
  let Z := affineKernelOutputProfile scale e center Ψ
  let D := 2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  have hbound := affineKernelOutputProfile_high_le_core_energy hscale hE hlarge hcutoff
    e hdet he hei center hΨ hΨc hcore O hO
  change (∑ k ∈ O, Z k ^ 2 / frequencyMagnitude k) ≤ 81 * (scale / cutoff) * E ^ 4 * D at hbound
  have hweight (k : WaveVector) (hk : k ∈ O) :
      (frequencyMagnitude k ^ 2)⁻¹ ≤ cutoff⁻¹ * (frequencyMagnitude k)⁻¹ := by
    have hfreq : 0 < frequencyMagnitude k := hcutoff.trans_le (hO k hk)
    have hinv : (frequencyMagnitude k)⁻¹ ≤ cutoff⁻¹ := (inv_le_inv₀ hfreq hcutoff).2 (hO k hk)
    calc
      _ = (frequencyMagnitude k)⁻¹ * (frequencyMagnitude k)⁻¹ := by rw [← inv_pow, pow_two]
      _ ≤ cutoff⁻¹ * (frequencyMagnitude k)⁻¹ :=
        mul_le_mul_of_nonneg_right hinv (le_of_lt (inv_pos.mpr hfreq))
  calc
    _ ≤ ∑ k ∈ O, cutoff⁻¹ * (Z k ^ 2 / frequencyMagnitude k) := by
      apply Finset.sum_le_sum
      intro k hk
      have h := mul_le_mul_of_nonneg_left (hweight k hk) (sq_nonneg (Z k))
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
    _ = cutoff⁻¹ * ∑ k ∈ O, Z k ^ 2 / frequencyMagnitude k := (Finset.mul_sum _ _ _).symm
    _ ≤ cutoff⁻¹ * (81 * (scale / cutoff) * E ^ 4 * D) :=
      mul_le_mul_of_nonneg_left hbound (le_of_lt (inv_pos.mpr hcutoff))
    _ = _ := by dsimp only [D]; field_simp [hcutoff.ne'] <;> ring

end NavierStokes
