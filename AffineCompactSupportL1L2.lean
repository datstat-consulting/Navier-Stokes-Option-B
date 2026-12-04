import AffineFramePayment

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- On a compact spatial support, the square of the L¹ norm is bounded
    by the support volume times the squared L² norm. -/
theorem sq_integral_norm_le_support_volume_mul_integral_sq
    {E : Type*} [NormedAddCommGroup E] {F : Space → E} (hF : Continuous F)
    {K : Set Space} (hK : IsCompact K) (hKs : MeasurableSet K) (hsupport : tsupport F ⊆ K) :
    (∫ y, ‖F y‖) ^ 2 ≤ (volume K).toReal * ∫ y, ‖F y‖ ^ 2 := by
  let μ : Measure Space := volume.restrict K
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hμ : μ.real univ = (volume K).toReal := by
    change (volume.restrict K).real univ = _
    rw [measureReal_def, Measure.restrict_apply_univ]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have hmem : MemLp (fun y => ‖F y‖) (ENNReal.ofReal 2) μ := by
    refine MemLp.of_bound hF.norm.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hKs] with y hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC y hy
  have hone : MemLp (fun _ : Space => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun y => norm_nonneg (F y))
    (Eventually.of_forall fun _ : Space => (zero_le_one : (0 : ℝ) ≤ 1)) hmem hone
  have hbound : (∫ y in K, ‖F y‖) ≤ Real.sqrt (∫ y in K, ‖F y‖ ^ 2) * Real.sqrt (volume K).toReal := by
    simp only [mul_one, Real.rpow_two, one_pow, ← Real.sqrt_eq_rpow, integral_const,
      smul_eq_mul, hμ, mul_one] at hh
    exact hh
  have hnorm : 0 ≤ ∫ y in K, ‖F y‖ := integral_nonneg fun _ => norm_nonneg _
  have hsq : 0 ≤ ∫ y in K, ‖F y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hzero (y : Space) (hy : y ∉ K) : F y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hsupport h))
  have hwhole₁ : (∫ y in K, ‖F y‖) = ∫ y, ‖F y‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hzero y hy])
  have hwhole₂ : (∫ y in K, ‖F y‖ ^ 2) = ∫ y, ‖F y‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hzero y hy])
  have h := pow_le_pow_left₀ hnorm hbound 2
  rw [mul_pow, Real.sq_sqrt hsq, Real.sq_sqrt ENNReal.toReal_nonneg] at h
  rw [hwhole₁, hwhole₂] at h
  nlinarith

end NavierStokes
