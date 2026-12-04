import PeriodicAffineHighSourceEnergy
import PeriodicAffineTwoLowEnergyControl

open Filter MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- On a normalized time interval, the high second-input affine test
    has squared physical-time norm bounded by `2 * scale / cutoff` times
    the existing moving-test energy. -/
theorem norm_sq_affineMovingHighSecondPhysicalTest_le_energy_ratio
    {duration origin M E R cutoff : ℝ} (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ)) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * R < (scale : ℝ)) (hscaleCutoff : (scale : ℝ) ≤ cutoff)
    (hseparate : 2 * M ≤ cutoff) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, cutoff ≤ frequencyMagnitude k)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
      ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (hsupport : ∃ K : Set Space, IsCompact K ∧ ∀ t ∈ Icc 0 duration,
      ContDiff ℝ 1 (Ψ t) ∧ tsupport (Ψ t) ⊆ K)
    (hcore : ∀ t ∈ Icc 0 duration, ∀ y ∈ tsupport (Ψ t), ‖e t y‖ ≤ R)
    {t : ℝ} (ht : t ∈ Icc 0 duration)
    (henergy : IntervalIntegrable (fun τ => affineResidualTestEnergy E R (Ψ τ)) volume 0 t)
    (hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
      2 (ownershipTimeMeasure origin (physicalTime scale origin t))) :
    ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q)‖ ^ 2 ≤
      (2 * (scale : ℝ) / cutoff) * ∫ τ in Ioc 0 t, affineResidualTestEnergy E R (Ψ τ) := by
  let a : ℝ := scale
  let W (τ : ℝ) := (2 * a / cutoff) * affineResidualTestEnergy E R (Ψ τ)
  let finish := physicalTime scale origin t
  let μ := ownershipTimeMeasure origin finish
  let g (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) •
    affineMovingResidualPhysicalTest scale origin M S center e Ψ q
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hc : 0 < cutoff := ha0.trans_le hscaleCutoff
  have hstart : origin ≤ finish := by
    dsimp only [finish, physicalTime]
    simpa only [add_comm] using le_add_of_nonneg_right (mul_nonneg (sq_nonneg ((scale : ℝ)⁻¹)) ht.1)
  have hnormStart : normalizedTime a origin origin = 0 := by simp [normalizedTime]
  have hnormFinish : normalizedTime a origin finish = t := by
    dsimp only [finish, normalizedTime, physicalTime, a]
    field_simp [scale.ne_zero]
    <;> ring
  obtain ⟨K, hK, hsmooth⟩ := hsupport
  have hpoint (q : ℝ) (hq : q ∈ Ioc origin finish) : ‖g q‖ ^ 2 ≤
      a ^ 2 * W (normalizedTime a origin q) := by
    let τ := normalizedTime a origin q
    have hτ : τ ∈ Icc 0 duration := by
      constructor
      · dsimp only [τ, normalizedTime]
        exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq.1.le)
      · exact ((normalizedTime_monotone a origin hq.2).trans_eq hnormFinish).trans ht.2
    have hΨc : HasCompactSupport (Ψ τ) := hK.of_isClosed_subset (isClosed_tsupport _) (hsmooth τ hτ).2
    have hs := norm_sq_finiteAffineResidualSource_high_le_test_energy hM ha hMscale hE hR hlarge
      hscaleCutoff hseparate S hS (e τ) (hdet τ hτ) (hframe τ hτ).1 (hframe τ hτ).2
      (center τ) (hsmooth τ hτ).1 hΨc (hcore τ hτ)
    have heq : (2 / (a * cutoff)) * affineResidualTestEnergy E R (Ψ τ) = a⁻¹ ^ 2 * W τ := by
      dsimp only [W]
      field_simp [ha0.ne', hc.ne']
      <;> ring
    have hs' : ‖affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ^ 2 ≤
        a⁻¹ ^ 2 * W τ := by
      change ‖affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ^ 2 ≤
        (2 / (a * cutoff)) * affineResidualTestEnergy E R (Ψ τ) at hs
      exact hs.trans_eq heq
    have hnorm : ‖g q‖ ^ 2 = a ^ 4 * ‖affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ^ 2 := by
      dsimp only [g, a]
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      ring
    rw [hnorm]
    calc
      _ ≤ a ^ 4 * (a⁻¹ ^ 2 * W τ) := mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = _ := by field_simp [ha0.ne'] <;> ring
  have htime : IntervalIntegrable (fun q => a ^ 2 * W (normalizedTime a origin q)) volume origin finish := by
    have henergy' : IntervalIntegrable W volume 0 t := henergy.const_mul (2 * a / cutoff)
    have h := ((henergy'.comp_mul_left (c := a ^ 2)).comp_sub_right origin).const_mul (a ^ 2)
    convert h using 1 <;> simp [W, a, finish, normalizedTime, physicalTime, div_eq_mul_inv, inv_pow, mul_comm]
  have htimeInt : Integrable (fun q => a ^ 2 * W (normalizedTime a origin q)) μ := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hstart).mp htime
  have hgInt : Integrable (fun q => ‖g q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hnormLp : ‖hg.toLp g‖ ^ 2 = ∫ q, ‖g q‖ ^ 2 ∂μ := by
    calc
      _ = ∫ q, ‖(hg.toLp g) q‖ ^ 2 ∂μ := (integral_sq_norm_lp_eq _).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with q hq
        rw [hq]
  rw [hnormLp]
  calc
    _ ≤ ∫ q, a ^ 2 * W (normalizedTime a origin q) ∂μ := by
      apply integral_mono_ae hgInt htimeInt
      filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc origin finish) from measurableSet_Ioc)] with q hq
      exact hpoint q hq
    _ = ∫ τ in Ioc (normalizedTime a origin origin) (normalizedTime a origin finish), W τ :=
      integral_normalizedTime_pullback_real ha0 hstart W
    _ = _ := by rw [hnormStart, hnormFinish]; exact integral_const_mul _ _

end NavierStokes
