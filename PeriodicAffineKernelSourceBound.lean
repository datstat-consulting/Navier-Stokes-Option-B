import PeriodicAffinePointwiseMixedSource
import PeriodicAffineKernelMixedProfile

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- The actual affine source test is controlled by the output- and
    second-input-frequency profiles of its chart test, including zero
    output. -/
theorem norm_sq_finiteAffineResidualSource_le_chart_profiles
    {M : ℝ} (hM : 1 ≤ M) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (a : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) {Ψ : Space → Space}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    let J := affineResidualInputPairs M S
    let O := (J.image fun z => z.1.1 + z.2.1).erase 0
    let Zout := affineKernelOutputProfile a e center Ψ
    let Zlow := affineKernelLowProfile a e center Ψ
    ‖finitePeriodicSourceTest 1 J (affineResidualSourceKernel a e center Ψ)‖ ^ 2 ≤
      2 * ((9 * (‖(a⁻¹ : ℂ)‖ * Zout 0) ^ 2 *
            ((((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)) +
          360 * ‖(a⁻¹ : ℂ)‖ ^ 2 * ∑ k ∈ O, Zout k ^ 2 / frequencyMagnitude k) +
        18 * ((2 * M) + (5 * M) ^ 3) *
          ∑ k ∈ S, Zlow k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹) := by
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
        (1 + 1 * frequencyMagnitude z.1.1) * affineKernelLowProfile a e center Ψ z.2.1 := by
    rcases z with ⟨⟨n, j⟩, ⟨k, i⟩⟩
    simpa only [one_mul] using norm_affineResidualSourceKernel_le_mixed_profile a e center hΨ hΨc n k j i
  have h := norm_sq_finiteAffineSource_le_pointwise_mixed_profiles hM (norm_nonneg (a⁻¹ : ℂ))
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    S O hS hO (affineResidualSourceKernel a e center Ψ)
    (affineKernelOutputProfile a e center Ψ) (affineKernelLowProfile a e center Ψ)
    (affineKernelOutputProfile_nonneg a e center Ψ)
    (fun k _ => affineKernelLowProfile_nonneg a e center Ψ k) hcover hpoint
  simpa only [one_pow, one_mul] using h

end NavierStokes
