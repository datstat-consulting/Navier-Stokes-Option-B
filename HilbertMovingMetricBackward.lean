import HilbertMovingMetricEnergy

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 3000000 in
/-- Backward annular decay and its square estimate in a moving metric,
    after the metric derivative cancels the stretching work. -/
theorem movingMetric_backward_decay_and_square
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (F F' S : ℝ → E →L[ℝ] E) (z f : ℝ → E)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt F (F' t) (Icc a b) t)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (S t (z t) + f t) (Icc a b) t)
    (hcancel : ∀ t ∈ Icc a b, F' t (z t) + F t (S t (z t)) = 0)
    (hgap : ∀ t ∈ Icc a b,
      κ * ‖F t (z t)‖ ^ 2 ≤ ⟪F t (z t), F t (f t)⟫_ℝ) :
    (∀ t ∈ Icc a b, ‖F t (z t)‖ ≤ Real.exp (-κ * (b - t)) * ‖F b (z b)‖) ∧
    (∫ t in a..b, ‖F t (z t)‖ ^ 2) ≤ ‖F b (z b)‖ ^ 2 / (2 * κ) := by
  let y (t : ℝ) := F t (z t)
  have hy (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt y (F t (f t)) (Icc a b) t :=
    hasDerivWithinAt_movingMetric_of_stretch_cancellation (hF t ht) (hz t ht) (hcancel t ht)
  have hT : 0 ≤ b - a := sub_nonneg.mpr hab
  have hback : MapsTo (fun t : ℝ => b - t) (Icc 0 (b - a)) (Icc a b) := by
    intro t ht
    exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hforward : MapsTo (fun t : ℝ => b - t) (Icc a b) (Icc 0 (b - a)) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩
  have hreverse (t : ℝ) (ht : t ∈ Icc 0 (b - a)) :
      HasDerivWithinAt (fun s => y (b - s)) (-(F (b - t) (f (b - t)))) (Icc 0 (b - a)) t := by
    have hclock : HasDerivAt (fun s : ℝ => b - s) (-1) t := by
      simpa using (hasDerivAt_const t b).sub (hasDerivAt_id t)
    have h := (hy (b - t) (hback ht)).scomp t hclock.hasDerivWithinAt hback
    simpa only [neg_one_smul, Function.comp_apply] using h
  have hgrowth (t : ℝ) (ht : t ∈ Icc 0 (b - a)) :
      ⟪y (b - t), -(F (b - t) (f (b - t)))⟫_ℝ ≤ -κ * ‖y (b - t)‖ ^ 2 := by
    rw [inner_neg_right, neg_mul]
    exact neg_le_neg (hgap (b - t) (hback ht))
  have hdecay (t : ℝ) (ht : t ∈ Icc a b) :
      ‖y t‖ ≤ Real.exp (-κ * (b - t)) * ‖y b‖ := by
    have h := norm_le_exp_of_hasDerivWithinAt_growth hT hreverse hgrowth (b - t) (hforward ht)
    simpa only [sub_sub_cancel, sub_zero] using h
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  exact ⟨hdecay, integral_sq_norm_annular_adjoint_le hab hκ hyc hdecay⟩

end NavierStokes
