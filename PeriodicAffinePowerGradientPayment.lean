import PeriodicDynamicAffinePowerStage

open Filter MeasureTheory Set

namespace NavierStokes

/-- On a regular physical interval, the squared space-time source norm is
    exactly the time integral of squared gradient energy. -/
theorem SolvesOn.physicalSourceTime_norm_sq_eq_gradientEnergy_sq
    {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hs : s < T) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let hF := hu.memLp_physicalPeriodicSource hr hs
    ‖hF.toLp F‖ ^ 2 = ∫ q in Ioc r s, (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2 := by
  intro F hF
  calc
    _ = ∫ q, ‖(hF.toLp F) q‖ ^ 2 ∂ownershipTimeMeasure r s := (integral_sq_norm_lp_eq _).symm
    _ = ∫ q in Ioc r s, (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp,
        ae_restrict_mem (show MeasurableSet (Ioc r s) from measurableSet_Ioc)] with q hqF hq
      rw [hqF]
      have hclock : physicalTime 1 0 q = q := by simp [physicalTime]
      have hreg : physicalTime 1 0 q ∈ Ico 0 T := by
        rw [hclock]
        exact ⟨hr.trans hq.1.le, hq.2.trans_lt hs⟩
      change ‖normalizedFourierSourceAt hu zero_lt_one 0 q‖ ^ 2 = _
      rw [normalizedFourierSourceAt, dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0,
        inv_one, one_mul, hclock]

/-- A high-input source payment is an explicit payment in the integral
    of squared physical gradient energy on the same detecting interval. -/
theorem AffineHighSourcePayment.gradientEnergy_sq_payment
    {T ν origin d C budget : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {horigin : 0 ≤ origin} {scale : ℝˣ} {t : ℝ}
    (h : AffineHighSourcePayment (d := d) (C := C) (budget := budget) hu horigin scale t) :
    d ^ 2 * (C * Real.sqrt (scale : ℝ)) ≤
      2 * budget * ∫ q in Ioc origin (physicalTime scale origin t),
        (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2 := by
  obtain ⟨hT, hpay⟩ := h
  dsimp only at hpay
  rw [hu.physicalSourceTime_norm_sq_eq_gradientEnergy_sq horigin hT] at hpay
  exact hpay

end NavierStokes
