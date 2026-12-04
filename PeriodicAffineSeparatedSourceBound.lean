import PeriodicAffineThreeProfileSource
import PeriodicAffineKernelSeparatedProfiles

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- The actual affine source test keeps the distinct low-frequency powers
    for the constant and first-frequency terms. -/
theorem norm_sq_finiteAffineResidualSource_le_separated_profiles
    {M : ℝ} (hM : 1 ≤ M) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (a : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) {Ψ : Space → Space}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    let J := affineResidualInputPairs M S
    let O := (J.image fun z => z.1.1 + z.2.1).erase 0
    let Zout := affineKernelOutputProfile a e center Ψ
    let Zlinear := affineKernelLinearProfile a e center Ψ
    ‖finitePeriodicSourceTest 1 J (affineResidualSourceKernel a e center Ψ)‖ ^ 2 ≤
      2 * ((9 * (‖(a⁻¹ : ℂ)‖ * Zout 0) ^ 2 *
            ((((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)) +
          360 * ‖(a⁻¹ : ℂ)‖ ^ 2 * ∑ k ∈ O, Zout k ^ 2 / frequencyMagnitude k) +
        2 * (18 * (2 * M) * ∑ k ∈ S,
            (‖(a⁻¹ : ℂ)‖ * Zout k) ^ 2 * (frequencyMagnitude k ^ 2)⁻¹ +
          18 * (5 * M) ^ 3 * ∑ k ∈ S, Zlinear k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹)) := by
  classical
  dsimp only
  let J := affineResidualInputPairs M S
  let O := (J.image fun z => z.1.1 + z.2.1).erase 0
  have hO : (0 : WaveVector) ∉ O := by simp [O]
  have hcover (z : PeriodicSourceIndex) (hz : z ∈ J) (hne : z.1.1 + z.2.1 ≠ 0) :
      z.1.1 + z.2.1 ∈ O := by
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hz⟩
  have hpoint (z : PeriodicSourceIndex) (_hz : z ∈ J) :
      ‖affineResidualSourceKernel a e center Ψ z‖ ≤
        ‖(a⁻¹ : ℂ)‖ * affineKernelOutputProfile a e center Ψ (z.1.1 + z.2.1) +
        (‖(a⁻¹ : ℂ)‖ * affineKernelOutputProfile a e center Ψ z.2.1 +
          frequencyMagnitude z.1.1 * affineKernelLinearProfile a e center Ψ z.2.1) := by
    rcases z with ⟨⟨n, j⟩, ⟨k, i⟩⟩
    simpa only [add_assoc] using norm_affineResidualSourceKernel_le_separated_profiles a e center hΨ hΨc n k j i
  exact norm_sq_finiteAffineSource_le_three_profiles hM (norm_nonneg (a⁻¹ : ℂ)) S O hS hO
    (affineResidualSourceKernel a e center Ψ) (affineKernelOutputProfile a e center Ψ)
    (fun k => ‖(a⁻¹ : ℂ)‖ * affineKernelOutputProfile a e center Ψ k)
    (affineKernelLinearProfile a e center Ψ) (affineKernelOutputProfile_nonneg a e center Ψ)
    (fun k _ => mul_nonneg (norm_nonneg _) (affineKernelOutputProfile_nonneg a e center Ψ k))
    (fun k _ => affineKernelLinearProfile_nonneg a e center Ψ k) hcover hpoint

end NavierStokes
