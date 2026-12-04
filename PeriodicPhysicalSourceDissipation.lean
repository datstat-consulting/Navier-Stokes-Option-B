import PeriodicSourceOwnership

open Filter MeasureTheory Set

namespace NavierStokes

/-- On a regular physical interval, the time integral of the physical
    source norm equals the dissipation on that interval divided by viscosity. -/
theorem SolvesOn.integral_norm_physicalPeriodicSource_eq_dissipation
    {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (a : Space) :
    (∫ t in Ioc r s, ‖normalizedFourierSourceAt hu zero_lt_one 0 t‖) =
      (dissipationMeasure T ν a u (Ioc r s)).toReal / ν := by
  let center : ℝ → Space := fun _ => 0
  let E := normalizedGradientIntegral 1 0 a center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  have hclock (t : ℝ) : physicalTime 1 0 t = t := by simp [physicalTime]
  have hpoint (t : ℝ) (ht : t ∈ Ioc r s) : ‖normalizedFourierSourceAt hu zero_lt_one 0 t‖ = E t := by
    have hreg : physicalTime 1 0 t ∈ Ico 0 T := by
      rw [hclock]
      exact ⟨hr.trans ht.1.le, ht.2.trans_lt hs⟩
    exact norm_normalizedFourierSourceAt hu zero_lt_one hreg a center
  calc
    _ = ∫ t in Ioc r s, E t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hpoint t ht
    _ = _ := by
      simpa only [E, normalizedTime, one_pow, sub_zero, one_mul] using
        normalizedDissipation_integral_eq_refl (origin := 0) hu.velocitySmooth hν zero_lt_one hr hrs hs a center

end NavierStokes
