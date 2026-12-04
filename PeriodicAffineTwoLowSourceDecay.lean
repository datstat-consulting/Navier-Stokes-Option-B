import PeriodicAffineSeparatedSourceBound
import PeriodicAffineWeightedOutputProfiles
import PeriodicAffineWeightedLinearRatio
import PeriodicAffineWeightedOutputLow

open MeasureTheory

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- The normalized affine finite-source test has inverse-square root
    decay in squared norm, with the spatial L¹ and L² test energies kept
    explicit. -/
theorem norm_sq_finiteAffineResidualSource_le_twoLow_ratio
    {M scale E R : ℝ} (hM : 1 ≤ M) (hscale : 1 ≤ scale) (hMscale : M ≤ scale)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hlarge : 2 * R < scale)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (hSupper : ∀ k ∈ S, frequencyMagnitude k ≤ M)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) :
    let U := 2 * (∫ y, ‖Ψ y‖) ^ 2 + ∫ y, ‖Ψ y‖ ^ 2
    let D := 2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
    let C := (((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)
    ‖finitePeriodicSourceTest 1 (affineResidualInputPairs M S)
        (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
      scale⁻¹ ^ 2 * (M / scale) * (2 * ((729 * C + 58320) * E ^ 4 * D +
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
  have hOupper (k : WaveVector) (hk : k ∈ O) : frequencyMagnitude k ≤ 2 * M := by
    obtain ⟨_, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hk).2
    obtain ⟨hfirst, hsecond⟩ := Finset.mem_product.mp hz
    have hn := (mem_annularCutoffModes.mp (Finset.mem_product.mp hfirst).1).2
    have hk := hSupper _ (Finset.mem_product.mp hsecond).1
    exact (frequencyMagnitude_add_le _ _).trans (by linarith)
  have hout : W ≤ 162 * (M / scale) * E ^ 4 * D := by
    have h := affineKernelOutputProfile_le_low_output_energy hscale hE hlarge (by positivity : 0 ≤ 2 * M)
      e hdet he hei center hΨ hΨc hcore O hO hOupper
    change W ≤ 81 * ((2 * M) / scale) * E ^ 4 * D at h
    convert h using 1 <;> ring
  have hconstProfile : V ≤ 81 * scale⁻¹ * E ^ 4 * D := hprofiles.2.1
  have hzero : Z 0 ^ 2 ≤ 81 * scale⁻¹ ^ 2 * E ^ 4 * D₁ := hprofiles.2.2
  have hratio : M / scale ≤ 1 := (div_le_one₀ ha).2 hMscale
  have hratio0 : 0 ≤ M / scale := div_nonneg (zero_le_one.trans hM) ha.le
  have hinvone : scale⁻¹ ≤ 1 := (inv_le_one₀ ha).2 hscale
  have hinvSqRatio : scale⁻¹ ^ 2 ≤ M / scale := by
    have h := mul_le_mul_of_nonneg_right (show scale⁻¹ ≤ M by linarith) hinv
    rw [div_eq_mul_inv]
    nlinarith
  have hsmall : scale⁻¹ ^ 2 * D₁ ≤ (M / scale) * D :=
    mul_le_mul hinvSqRatio hD₁D hD₁ hratio0
  have hzeroTerm : 9 * (scale⁻¹ * Z 0) ^ 2 * C ≤
      729 * C * scale⁻¹ ^ 2 * (M / scale) * E ^ 4 * D := by
    calc
      _ = (9 * scale⁻¹ ^ 2 * C) * (Z 0 ^ 2) := by ring
      _ ≤ (9 * scale⁻¹ ^ 2 * C) * (81 * scale⁻¹ ^ 2 * E ^ 4 * D₁) := by gcongr
      _ = (729 * C * scale⁻¹ ^ 2 * E ^ 4) * (scale⁻¹ ^ 2 * D₁) := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 729 * C * scale⁻¹ ^ 2 * E ^ 4 by positivity)]
  have houtTerm : 360 * scale⁻¹ ^ 2 * W ≤
      58320 * scale⁻¹ ^ 2 * (M / scale) * E ^ 4 * D := by
    calc
      _ ≤ 360 * scale⁻¹ ^ 2 * (162 * (M / scale) * E ^ 4 * D) := by gcongr
      _ = _ := by ring
  have hconstTerm : (2 * M) * ∑ k ∈ S, (scale⁻¹ * Z k) ^ 2 * (frequencyMagnitude k ^ 2)⁻¹ ≤
      162 * scale⁻¹ ^ 2 * (M / scale) * E ^ 4 * D := by
    calc
      _ = (2 * M) * (scale⁻¹ ^ 2 * V) := by
        dsimp only [V]
        simp only [mul_pow, Finset.mul_sum, mul_assoc]
      _ ≤ (2 * M) * (scale⁻¹ ^ 2 * (81 * scale⁻¹ * E ^ 4 * D)) := by gcongr
      _ = _ := by field_simp [ha.ne'] <;> ring
  have hlinear := affineKernelLinearInput_le_weighted_core_energy_ratio hM hscale hMscale hE hR hlarge
    e hdet he hei center hΨ hΨc hcore S
  have hratioCube : (M / scale) ^ 3 ≤ M / scale := by
    nlinarith [sq_nonneg (M / scale), sq_nonneg (1 - M / scale)]
  have hlinear' : (5 * M) ^ 3 * ∑ k ∈ S, L k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹ ≤
      1640250 * scale⁻¹ ^ 2 * (M / scale) * (E ^ 6 * U + E ^ 4 * R ^ 2 * D) := by
    refine hlinear.trans ?_
    gcongr
  have hsource := norm_sq_finiteAffineResidualSource_le_separated_profiles hM S hS scale e center hΨ hΨc
  simp only [hcoeff] at hsource
  change ‖finitePeriodicSourceTest 1 J (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
    2 * ((9 * (scale⁻¹ * Z 0) ^ 2 * C + 360 * scale⁻¹ ^ 2 * W) +
      2 * (18 * (2 * M) * ∑ k ∈ S, (scale⁻¹ * Z k) ^ 2 * (frequencyMagnitude k ^ 2)⁻¹ +
        18 * (5 * M) ^ 3 * ∑ k ∈ S, L k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹)) at hsource
  nlinarith

end NavierStokes
