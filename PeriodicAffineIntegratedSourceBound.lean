import PeriodicAffineDecaySourceBound
import PeriodicAffineMovingPhysicalSource
import PeriodicSourceOwnership
import LacunaryCompactness

open Filter MeasureTheory Set

namespace NavierStokes

/-- Spatial test energy appearing in the root-independent affine source
    bound. -/
noncomputable def affineResidualTestEnergy (E R : ℝ) (Ψ : Space → Space) : ℝ :=
  let U := 2 * (∫ y, ‖Ψ y‖) ^ 2 + ∫ y, ‖Ψ y‖ ^ 2
  let D := 2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  let C := (((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)
  2 * ((729 * C + 29160) * E ^ 4 * D +
    36 * (162 * E ^ 4 * D + 1640250 * (E ^ 6 * U + E ^ 4 * R ^ 2 * D)))

/-- The physical-time pullback of a real test energy preserves its
    normalized-time integral. -/
theorem integral_normalizedTime_pullback_real {scale origin r s : ℝ} (hscale : 0 < scale) (hrs : r ≤ s)
    (W : ℝ → ℝ) :
    (∫ t in Ioc r s, scale ^ 2 * W (normalizedTime scale origin t)) =
      ∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s), W τ := by
  have hNorm := normalizedTime_monotone scale origin hrs
  rw [← intervalIntegral.integral_of_le hrs, ← intervalIntegral.integral_of_le hNorm]
  have hinv (τ : ℝ) : normalizedTime scale origin (physicalTime scale origin τ) = τ := by
    unfold normalizedTime physicalTime
    field_simp [hscale.ne']
    <;> ring
  have h := intervalIntegral.integral_comp_mul_add
    (a := normalizedTime scale origin r) (b := normalizedTime scale origin s) (c := scale⁻¹ ^ 2)
    (fun t => W (normalizedTime scale origin t)) (pow_ne_zero _ (inv_ne_zero hscale.ne')) origin
  change (∫ τ in normalizedTime scale origin r..normalizedTime scale origin s,
    W (normalizedTime scale origin (physicalTime scale origin τ))) =
    (scale⁻¹ ^ 2)⁻¹ • (∫ t in physicalTime scale origin (normalizedTime scale origin r)..
      physicalTime scale origin (normalizedTime scale origin s), W (normalizedTime scale origin t)) at h
  simp_rw [hinv, physicalTime_normalizedTime hscale.ne', inv_pow, inv_inv, smul_eq_mul] at h
  exact (intervalIntegral.integral_const_mul (scale ^ 2) (fun t => W (normalizedTime scale origin t))).trans h.symm

set_option maxHeartbeats 10000000 in
/-- The physical-time affine source test is bounded by the integrated
    normalized test energy, uniformly in the root and finite input list. -/
theorem norm_sq_affineMovingResidualPhysicalTest_le_integrated_energy
    {duration origin M E R : ℝ} (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ)) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * R < (scale : ℝ)) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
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
      ∫ τ in Ioc 0 t, affineResidualTestEnergy E R (Ψ τ) := by
  let a : ℝ := scale
  let W (τ : ℝ) := affineResidualTestEnergy E R (Ψ τ)
  let finish := physicalTime scale origin t
  let μ := ownershipTimeMeasure origin finish
  let g (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) •
    affineMovingResidualPhysicalTest scale origin M S center e Ψ q
  have ha0 : 0 < a := zero_lt_one.trans_le ha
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
    have hs := norm_sq_finiteAffineResidualSource_le_core_energy_decay hM ha hMscale hE hR hlarge S hS
      (e τ) (hdet τ hτ) (hframe τ hτ).1 (hframe τ hτ).2 (center τ) (hsmooth τ hτ).1 hΨc (hcore τ hτ)
    change ‖affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ^ 2 ≤
      a⁻¹ ^ 2 * W τ at hs
    have hnorm : ‖g q‖ ^ 2 = a ^ 4 * ‖affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ^ 2 := by
      dsimp only [g, a]
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      ring
    rw [hnorm]
    calc
      _ ≤ a ^ 4 * (a⁻¹ ^ 2 * W τ) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by field_simp [ha0.ne'] <;> ring
  have htime : IntervalIntegrable (fun q => a ^ 2 * W (normalizedTime a origin q)) volume origin finish := by
    have h := ((henergy.comp_mul_left (c := a ^ 2)).comp_sub_right origin).const_mul (a ^ 2)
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
    _ = _ := by rw [hnormStart, hnormFinish]

end NavierStokes
