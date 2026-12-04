import PeriodicAffineLatticeSourceEstimate
import GalerkinHeatEstimate

open MeasureTheory Set

namespace NavierStokes

/-- One entry of the periodic pressure multiplier. Its output at zero is zero. -/
noncomputable def periodicPressureMultiplier (k : WaveVector) (i j : Fin 3) : ℂ :=
  -((k i : ℂ) * (k j : ℂ)) / (waveLengthSq k : ℂ)

@[simp] theorem periodicPressureMultiplier_zero (i j : Fin 3) : periodicPressureMultiplier 0 i j = 0 := by
  simp [periodicPressureMultiplier]

theorem norm_periodicPressureMultiplier_le_one (k : WaveVector) (i j : Fin 3) :
    ‖periodicPressureMultiplier k i j‖ ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk]
  have hp := waveLengthSq_pos hk
  rw [periodicPressureMultiplier, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, div_le_one hp]
  have hcoord (i : Fin 3) : ‖(k i : ℂ)‖ ≤ Real.sqrt (waveLengthSq k) := by
    rw [Complex.norm_intCast]
    simpa only [Real.norm_eq_abs] using wave_coordinate_le k i
  calc
    _ ≤ Real.sqrt (waveLengthSq k) * Real.sqrt (waveLengthSq k) :=
      mul_le_mul (hcoord i) (hcoord j) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [← pow_two, Real.sq_sqrt hp.le]

/-- The two-input source test for the mean-free pressure against an affine
    scalar profile, with the physical pressure normalization included. -/
noncomputable def affineShellPressureKernel (scale : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (F : Space → ℂ) (z : PeriodicSourceIndex) : ℂ :=
  let k := z.1.1 + z.2.1
  ((scale⁻¹ ^ 2 : ℝ) : ℂ) * periodicPressureMultiplier k z.2.2 z.1.2 *
    affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- A pressure-shell test supported in one affine period cell has squared
    normalized source norm bounded by a constant times `scale⁻²`. -/
theorem exists_affineShellPressureKernel_source_bound
    {scale : ℝ} (hscale : 1 ≤ scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) :
    let H := affineShellPressureKernel scale e center F
    ∃ hk : Summable (periodicSourceKernelWeight H),
      ‖periodicSourceTest zero_lt_one H hk‖ ^ 2 ≤
        360 * scale⁻¹ ^ 2 * (2 * (∫ y, ‖F y‖) ^ 2 + ∫ y, ‖F y‖ ^ 2) := by
  intro H
  have hscale0 : 0 < scale := zero_lt_one.trans_le hscale
  have hH (z : PeriodicSourceIndex) : let k := z.1.1 + z.2.1
      ‖H z‖ ≤ scale⁻¹ ^ 2 * frequencyMagnitude k *
        (‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ / frequencyMagnitude k) := by
    intro k
    change ‖((scale⁻¹ ^ 2 : ℝ) : ℂ) * periodicPressureMultiplier k z.2.2 z.1.2 * _‖ ≤ _
    by_cases hk : k = 0
    · rw [hk, periodicPressureMultiplier_zero, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (frequencyMagnitude_nonneg _))
        (div_nonneg (norm_nonneg _) (frequencyMagnitude_nonneg _))
    have hfreq : frequencyMagnitude k ≠ 0 :=
      (mul_pos (by positivity : 0 < 2 * Real.pi) (Real.sqrt_pos.mpr (waveLengthSq_pos hk))).ne'
    have hratio (C : ℝ) : scale⁻¹ ^ 2 * frequencyMagnitude k * (C / frequencyMagnitude k) =
        scale⁻¹ ^ 2 * C := by field_simp
    rw [hratio, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (norm_periodicPressureMultiplier_le_one k z.2.2 z.1.2) (sq_nonneg scale⁻¹)
  obtain ⟨hk, hbound⟩ := exists_affineSampled_periodicSourceTest_bound hscale zero_lt_one e hdet
    center corner hF hsupport H (scale⁻¹ ^ 2) hH
  refine ⟨hk, hbound.trans_eq ?_⟩
  field_simp [hscale0.ne']

end NavierStokes
