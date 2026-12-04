import PeriodicAffineKernelSourceBound
import PeriodicAffineOutputWeightedBound

open MeasureTheory

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- The output-frequency part of the actual affine source test is
    controlled by derivative energy, uniformly in the root scale. The
    second-input profile remains explicit. -/
theorem norm_sq_finiteAffineResidualSource_le_derivative_and_low_profile
    {M scale E R : ℝ} (hM : 1 ≤ M) (hscale : 1 ≤ scale) (hE : 1 ≤ E) (hlarge : 2 * R < scale)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) :
    let J := affineResidualInputPairs M S
    let Zlow := affineKernelLowProfile scale e center Ψ
    ‖finitePeriodicSourceTest 1 J (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
      2 * (((9 * ((((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)) + 360) *
          (162 * E ^ 4 * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2)) +
        18 * ((2 * M) + (5 * M) ^ 3) *
          ∑ k ∈ S, Zlow k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹) := by
  classical
  dsimp only
  let J := affineResidualInputPairs M S
  let O := (J.image fun z => z.1.1 + z.2.1).erase 0
  let Z := affineKernelOutputProfile scale e center Ψ
  let W := ∑ k ∈ O, Z k ^ 2 / frequencyMagnitude k
  let C := (((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)
  let D := ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  have hO : (0 : WaveVector) ∉ O := by simp [O]
  have hscale0 : 0 < scale := zero_lt_one.trans_le hscale
  have hW : 0 ≤ W := Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (frequencyMagnitude_nonneg _)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hcoeff : ‖(scale⁻¹ : ℂ)‖ = scale⁻¹ := by
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscale0.le]
  have hweighted : scale⁻¹ ^ 2 * (Z 0 ^ 2 + W) ≤ 162 * E ^ 4 * D :=
    affineKernelOutputProfile_weighted_le_core_derivative hscale hE hlarge e hdet he hei center hΨ hΨc hcore O hO
  have hcomparison : 9 * (scale⁻¹ * Z 0) ^ 2 * C + 360 * scale⁻¹ ^ 2 * W ≤
      (9 * C + 360) * (scale⁻¹ ^ 2 * (Z 0 ^ 2 + W)) := by
    have h₁ := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 360) (sq_nonneg scale⁻¹)) (sq_nonneg (Z 0))
    have h₂ := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 9 * C) (sq_nonneg scale⁻¹)) hW
    nlinarith
  have hout := hcomparison.trans (mul_le_mul_of_nonneg_left hweighted (by positivity : 0 ≤ 9 * C + 360))
  have h := norm_sq_finiteAffineResidualSource_le_chart_profiles hM S hS scale e center hΨ hΨc
  simp only [hcoeff] at h
  change ‖finitePeriodicSourceTest 1 J (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
    2 * ((9 * (scale⁻¹ * Z 0) ^ 2 * C + 360 * scale⁻¹ ^ 2 * W) +
      18 * ((2 * M) + (5 * M) ^ 3) *
        ∑ k ∈ S, (affineKernelLowProfile scale e center Ψ k) ^ 2 * (frequencyMagnitude k ^ 2)⁻¹) at h
  linarith

end NavierStokes
