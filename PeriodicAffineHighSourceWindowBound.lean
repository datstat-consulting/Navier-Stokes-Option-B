import PeriodicAffineIntegratedSourceBound

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- A uniform scaled pointwise source bound and an adjoint square budget
    give the physical-time L² source bound. -/
theorem norm_sq_physicalTime_source_window_le_square_budget
    {left right origin s t C B : ℝ} (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t) (hC : 0 ≤ C)
    {Z : Type*} [NormedAddCommGroup Z] (z : ℝ → Z) (g : ℝ → PhysicalPeriodicSource)
    (hpoint : ∀ τ ∈ Icc left right, (scale : ℝ) ^ 2 * ‖g τ‖ ^ 2 ≤ C * ‖z τ‖ ^ 2)
    (hzi : IntervalIntegrable (fun τ => ‖z τ‖ ^ 2) volume s t)
    (hzbound : (∫ τ in Ioc s t, ‖z τ‖ ^ 2) ≤ B)
    (hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q))
      2 (ownershipTimeMeasure (physicalTime scale origin s) (physicalTime scale origin t))) :
    ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q))‖ ^ 2 ≤ C * B := by
  let a : ℝ := scale
  let W (τ : ℝ) := C * ‖z τ‖ ^ 2
  let start := physicalTime scale origin s
  let finish := physicalTime scale origin t
  let μ := ownershipTimeMeasure start finish
  let G (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hstart : start ≤ finish := physicalTime_monotone a origin hst
  have hnormStart : normalizedTime a origin start = s := by
    dsimp only [start, normalizedTime, physicalTime, a]
    field_simp [scale.ne_zero]
    <;> ring
  have hnormFinish : normalizedTime a origin finish = t := by
    dsimp only [finish, normalizedTime, physicalTime, a]
    field_simp [scale.ne_zero]
    <;> ring
  have hGbound (q : ℝ) (hq : q ∈ Ioc start finish) : ‖G q‖ ^ 2 ≤
      a ^ 2 * W (normalizedTime a origin q) := by
    let τ := normalizedTime a origin q
    have hτ : τ ∈ Icc left right := by
      constructor
      · exact hs.1.trans (hnormStart.symm.trans_le (normalizedTime_monotone a origin hq.1.le))
      · exact ((normalizedTime_monotone a origin hq.2).trans_eq hnormFinish).trans ht.2
    have hnorm : ‖G q‖ ^ 2 = a ^ 4 * ‖g τ‖ ^ 2 := by
      dsimp only [G, a, τ]
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      ring
    rw [hnorm]
    calc
      _ = a ^ 2 * (a ^ 2 * ‖g τ‖ ^ 2) := by ring
      _ ≤ a ^ 2 * (C * ‖z τ‖ ^ 2) := mul_le_mul_of_nonneg_left (hpoint τ hτ) (sq_nonneg a)
      _ = _ := rfl
  have henergy : IntervalIntegrable W volume s t := hzi.const_mul C
  have htime : IntervalIntegrable (fun q => a ^ 2 * W (normalizedTime a origin q)) volume start finish := by
    have h := ((henergy.comp_mul_left (c := a ^ 2)).comp_sub_right origin).const_mul (a ^ 2)
    convert h using 1 <;> simp [W, a, start, finish, normalizedTime, physicalTime, div_eq_mul_inv, inv_pow, mul_comm]
  have htimeInt : Integrable (fun q => a ^ 2 * W (normalizedTime a origin q)) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hstart).mp htime
  have hgInt : Integrable (fun q => ‖G q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hnormLp : ‖hg.toLp G‖ ^ 2 = ∫ q, ‖G q‖ ^ 2 ∂μ := by
    calc
      _ = ∫ q, ‖(hg.toLp G) q‖ ^ 2 ∂μ := (integral_sq_norm_lp_eq _).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with q hq
        rw [hq]
  change ‖hg.toLp G‖ ^ 2 ≤ C * B
  rw [hnormLp]
  calc
    _ ≤ ∫ q, a ^ 2 * W (normalizedTime a origin q) ∂μ := by
      apply integral_mono_ae hgInt htimeInt
      filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc start finish) from measurableSet_Ioc)] with q hq
      exact hGbound q hq
    _ = ∫ τ in Ioc (normalizedTime a origin start) (normalizedTime a origin finish), W τ :=
      integral_normalizedTime_pullback_real ha0 hstart W
    _ = C * (∫ τ in Ioc s t, ‖z τ‖ ^ 2) := by rw [hnormStart, hnormFinish, integral_const_mul]
    _ ≤ C * B := mul_le_mul_of_nonneg_left hzbound hC

end NavierStokes
