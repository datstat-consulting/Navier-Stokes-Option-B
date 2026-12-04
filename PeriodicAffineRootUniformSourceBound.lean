import PeriodicAffineSeparatedSourceBound
import PeriodicAffineOutputWeightedBound
import PeriodicAffineConstantInputBound
import PeriodicAffineLinearInputBound

open MeasureTheory

namespace NavierStokes

set_option maxHeartbeats 8000000 in
/-- The affine finite-source test is bounded by the spatial energy of the
    normalized test and its derivative, with constants independent of the
    root scale and the finite second-input list. -/
theorem norm_sq_finiteAffineResidualSource_le_core_energy_uniform
    {M scale E R : ℝ} (hM : 1 ≤ M) (hscale : 1 ≤ scale) (hMscale : M ≤ scale)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hlarge : 2 * R < scale)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) :
    ‖finitePeriodicSourceTest 1 (affineResidualInputPairs M S)
        (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
      2 * (((9 * ((((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)) + 360) *
          (162 * E ^ 4 * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2)) +
        36 * (162 * E ^ 4 * (∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) +
          1640250 * (E ^ 6 * (∫ y, ‖Ψ y‖ ^ 2) + E ^ 4 * R ^ 2 * ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2))) := by
  classical
  let J := affineResidualInputPairs M S
  let O := (J.image fun z => z.1.1 + z.2.1).erase 0
  let Z := affineKernelOutputProfile scale e center Ψ
  let L := affineKernelLinearProfile scale e center Ψ
  let W := ∑ k ∈ O, Z k ^ 2 / frequencyMagnitude k
  let C := (((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)
  let U := ∫ y, ‖Ψ y‖ ^ 2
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
  have hconst := affineKernelConstantInput_le_core_derivative hM hscale0 hMscale hE hlarge e hdet he hei
    center hΨ hΨc hcore S hS
  have hlinear := affineKernelLinearInput_le_core_energy hM hscale0 hMscale hE hR hlarge e hdet he hei
    center hΨ hΨc hcore S hS
  simp only [hcoeff] at hconst
  have hsource := norm_sq_finiteAffineResidualSource_le_separated_profiles hM S hS scale e center hΨ hΨc
  simp only [hcoeff] at hsource
  change ‖finitePeriodicSourceTest 1 J (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
    2 * ((9 * (scale⁻¹ * Z 0) ^ 2 * C + 360 * scale⁻¹ ^ 2 * W) +
      2 * (18 * (2 * M) * ∑ k ∈ S, (scale⁻¹ * Z k) ^ 2 * (frequencyMagnitude k ^ 2)⁻¹ +
        18 * (5 * M) ^ 3 * ∑ k ∈ S, L k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹)) at hsource
  linarith

end NavierStokes
