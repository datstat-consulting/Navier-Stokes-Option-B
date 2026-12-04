import PeriodicAffineSeparatedSourceBound
import PeriodicAffineWeightedOutputProfiles
import PeriodicAffineWeightedLinearInput

open MeasureTheory

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- The normalized affine finite-source test has inverse-square root
    decay in squared norm, with the spatial L¹ and L² test energies kept
    explicit. -/
theorem norm_sq_finiteAffineResidualSource_le_core_energy_decay
    {M scale E R : ℝ} (hM : 1 ≤ M) (hscale : 1 ≤ scale) (hMscale : M ≤ scale)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hlarge : 2 * R < scale)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) :
    let U := 2 * (∫ y, ‖Ψ y‖) ^ 2 + ∫ y, ‖Ψ y‖ ^ 2
    let D := 2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
    let C := (((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)
    ‖finitePeriodicSourceTest 1 (affineResidualInputPairs M S)
        (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
      scale⁻¹ ^ 2 * (2 * ((729 * C + 29160) * E ^ 4 * D +
        36 * (162 * E ^ 4 * D + 1640250 * (E ^ 6 * U + E ^ 4 * R ^ 2 * D)))) := by
  classical
  dsimp only
  let J := affineResidualInputPairs M S
  let O := (J.image fun z => z.1.1 + z.2.1).erase 0
  let Z := affineKernelOutputProfile scale e center Ψ
  let L := affineKernelLinearProfile scale e center Ψ
  let W := ∑ k ∈ O, Z k ^ 2 / frequencyMagnitude k
  let V := ∑ k ∈ S, Z k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹
  let C := (((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)
  let U := 2 * (∫ y, ‖Ψ y‖) ^ 2 + ∫ y, ‖Ψ y‖ ^ 2
  let D := 2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  let D₁ := (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  have hinv : 0 ≤ scale⁻¹ := inv_nonneg.mpr ha.le
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD : 0 ≤ D := add_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hD₁ : 0 ≤ D₁ := sq_nonneg _
  have hD₁D : D₁ ≤ D := by
    dsimp only [D, D₁]
    have h : 0 ≤ ∫ y : Space, ‖fderiv ℝ Ψ y‖ ^ 2 := integral_nonneg fun y => sq_nonneg ‖fderiv ℝ Ψ y‖
    nlinarith [sq_nonneg (∫ y, ‖fderiv ℝ Ψ y‖)]
  have hO : (0 : WaveVector) ∉ O := by simp [O]
  have hcoeff : ‖(scale⁻¹ : ℂ)‖ = scale⁻¹ := by
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.le]
  have hprofiles := affineKernelOutputProfile_le_weighted_core_energy hscale hE hlarge e hdet he hei
    center hΨ hΨc hcore O S hO
  have hout : W ≤ 81 * E ^ 4 * D := hprofiles.1
  have hconstProfile : V ≤ 81 * scale⁻¹ * E ^ 4 * D := hprofiles.2.1
  have hzero : Z 0 ^ 2 ≤ 81 * scale⁻¹ ^ 2 * E ^ 4 * D₁ := hprofiles.2.2
  have hinvone : scale⁻¹ ≤ 1 := (inv_le_one₀ ha).2 hscale
  have hinvSq : scale⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hinv hinvone
  have hsmall : scale⁻¹ ^ 2 * D₁ ≤ D := by
    exact (mul_le_of_le_one_left hD₁ hinvSq).trans hD₁D
  have hzeroTerm : 9 * (scale⁻¹ * Z 0) ^ 2 * C ≤ 729 * C * scale⁻¹ ^ 2 * E ^ 4 * D := by
    calc
      _ = (9 * scale⁻¹ ^ 2 * C) * (Z 0 ^ 2) := by ring
      _ ≤ (9 * scale⁻¹ ^ 2 * C) * (81 * scale⁻¹ ^ 2 * E ^ 4 * D₁) :=
        mul_le_mul_of_nonneg_left hzero (by positivity)
      _ = (729 * C * scale⁻¹ ^ 2 * E ^ 4) * (scale⁻¹ ^ 2 * D₁) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  have houtTerm : 360 * scale⁻¹ ^ 2 * W ≤ 29160 * scale⁻¹ ^ 2 * E ^ 4 * D := by
    calc
      _ ≤ 360 * scale⁻¹ ^ 2 * (81 * E ^ 4 * D) := mul_le_mul_of_nonneg_left hout (by positivity)
      _ = _ := by ring
  have hratio : M / scale ≤ 1 := (div_le_one₀ ha).2 hMscale
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hconstTerm : (2 * M) * ∑ k ∈ S, (scale⁻¹ * Z k) ^ 2 * (frequencyMagnitude k ^ 2)⁻¹ ≤
      162 * scale⁻¹ ^ 2 * E ^ 4 * D := by
    calc
      _ = (2 * M) * (scale⁻¹ ^ 2 * V) := by
        dsimp only [V]
        simp only [mul_pow, Finset.mul_sum, mul_assoc]
      _ ≤ (2 * M) * (scale⁻¹ ^ 2 * (81 * scale⁻¹ * E ^ 4 * D)) := by gcongr
      _ = (162 * scale⁻¹ ^ 2 * E ^ 4 * D) * (M / scale) := by field_simp [ha.ne'] <;> ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hratio
  have hlinear := affineKernelLinearInput_le_weighted_core_energy hM hscale hMscale hE hR hlarge
    e hdet he hei center hΨ hΨc hcore S
  have hsource := norm_sq_finiteAffineResidualSource_le_separated_profiles hM S hS scale e center hΨ hΨc
  simp only [hcoeff] at hsource
  change ‖finitePeriodicSourceTest 1 J (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
    2 * ((9 * (scale⁻¹ * Z 0) ^ 2 * C + 360 * scale⁻¹ ^ 2 * W) +
      2 * (18 * (2 * M) * ∑ k ∈ S, (scale⁻¹ * Z k) ^ 2 * (frequencyMagnitude k ^ 2)⁻¹ +
        18 * (5 * M) ^ 3 * ∑ k ∈ S, L k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹)) at hsource
  linarith

end NavierStokes
