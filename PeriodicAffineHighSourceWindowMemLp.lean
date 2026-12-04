import PeriodicAffineHighSourceWindowBound

open Filter MeasureTheory Set

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- A measurable physical-time source with the normalized pointwise
    square bound belongs to the required ownership L² space. -/
theorem memLp_physicalTime_source_window_of_square_budget
    {left right origin s t C : ℝ} (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t) (hC : 0 ≤ C)
    {Z : Type*} [NormedAddCommGroup Z] (z : ℝ → Z) (g : ℝ → PhysicalPeriodicSource)
    (hpoint : ∀ τ ∈ Icc left right, (scale : ℝ) ^ 2 * ‖g τ‖ ^ 2 ≤ C * ‖z τ‖ ^ 2)
    (hzi : IntervalIntegrable (fun τ => ‖z τ‖ ^ 2) volume s t)
    (hmeas : AEStronglyMeasurable
      (fun q => (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q))
      (ownershipTimeMeasure (physicalTime scale origin s) (physicalTime scale origin t))) :
    MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q))
      2 (ownershipTimeMeasure (physicalTime scale origin s) (physicalTime scale origin t)) := by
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
  change MemLp G 2 μ
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  refine htimeInt.mono' (hmeas.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc start finish) from measurableSet_Ioc)] with q hq
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hGbound q hq

end NavierStokes
