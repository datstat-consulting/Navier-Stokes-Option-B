import HilbertMovingMetricBackward

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bounded annular reweighting inherits the square estimate from the
    moving metric when it is controlled by that metric on the trajectory. -/
theorem integral_sq_norm_reweight_le_of_movingMetric_decay
    {a b κ C : ℝ} (hab : a ≤ b) (hκ : 0 < κ) (hC : 0 ≤ C)
    (F : ℝ → E →L[ℝ] E) (T : E →L[ℝ] E) (z : ℝ → E)
    (hz : ContinuousOn z (Icc a b))
    (hcontrol : ∀ t ∈ Icc a b, ‖T (z t)‖ ≤ C * ‖F t (z t)‖)
    (hdecay : ∀ t ∈ Icc a b,
      ‖F t (z t)‖ ≤ Real.exp (-κ * (b - t)) * ‖F b (z b)‖) :
    (∫ t in a..b, ‖T (z t)‖ ^ 2) ≤ C ^ 2 * ‖F b (z b)‖ ^ 2 / (2 * κ) := by
  have hTcont : ContinuousOn (fun t => T (z t)) (Icc a b) :=
    T.continuous.comp_continuousOn hz
  have hTdecay (t : ℝ) (ht : t ∈ Icc a b) :
      ‖T (z t)‖ ≤ Real.exp (-κ * (b - t)) * ‖C • F b (z b)‖ := by
    calc
      _ ≤ C * ‖F t (z t)‖ := hcontrol t ht
      _ ≤ C * (Real.exp (-κ * (b - t)) * ‖F b (z b)‖) :=
        mul_le_mul_of_nonneg_left (hdecay t ht) hC
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]; ring
  have h := integral_sq_norm_annular_adjoint_le hab hκ hTcont hTdecay
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, mul_pow] using h

end NavierStokes
