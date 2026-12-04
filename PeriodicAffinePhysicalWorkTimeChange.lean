import PeriodicAffineIntegratedSourceBound

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- The affine time change turns the normalized work into the pairing
    with the physically rescaled source test. -/
theorem integral_physicalTime_source_eq_normalized_work
    {duration origin t : ℝ} (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (ht : t ∈ Icc 0 duration) (W : ℝ → ℝ)
    (g H : ℝ → PhysicalPeriodicSource)
    (hwork : ∀ τ ∈ Icc 0 duration, W τ =
      (⟪g τ, H (physicalTime scale origin τ)⟫_ℂ).re) :
    (∫ q in Ioc origin (physicalTime scale origin t),
      (⟪(((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q), H q⟫_ℂ).re) =
      ∫ τ in Ioc 0 t, W τ := by
  let a : ℝ := scale
  let finish := physicalTime scale origin t
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hstart : origin ≤ finish := by
    dsimp only [finish, physicalTime]
    simpa only [add_comm] using le_add_of_nonneg_right (mul_nonneg (sq_nonneg ((scale : ℝ)⁻¹)) ht.1)
  have hnormStart : normalizedTime a origin origin = 0 := by simp [normalizedTime]
  have hnormFinish : normalizedTime a origin finish = t := by
    dsimp only [finish, normalizedTime, physicalTime, a]
    field_simp [scale.ne_zero]
    <;> ring
  have hrescale (τ q : ℝ) :
      (⟪(((scale : ℝ) : ℂ) ^ 2) • g τ, H q⟫_ℂ).re =
        a ^ 2 * (⟪g τ, H q⟫_ℂ).re := by
    rw [← Complex.ofReal_pow, inner_smul_left, Complex.conj_ofReal, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, a]
  change (∫ q in Ioc origin finish,
    (⟪(((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime a origin q), H q⟫_ℂ).re) = _
  calc
    _ = ∫ q in Ioc origin finish, a ^ 2 * W (normalizedTime a origin q) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc origin finish) from measurableSet_Ioc)] with q hq
      have hτ : normalizedTime a origin q ∈ Icc 0 duration := by
        constructor
        · dsimp only [normalizedTime]
          exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq.1.le)
        · exact ((normalizedTime_monotone a origin hq.2).trans_eq hnormFinish).trans ht.2
      rw [hrescale, hwork _ hτ, physicalTime_normalizedTime ha0.ne']
    _ = ∫ τ in Ioc (normalizedTime a origin origin) (normalizedTime a origin finish), W τ :=
      integral_normalizedTime_pullback_real ha0 hstart W
    _ = _ := by rw [hnormStart, hnormFinish]

end NavierStokes
