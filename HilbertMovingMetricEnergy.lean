import HilbertLinearEvolution

open Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of a moving metric is part of the energy balance.
    A matching stretching term cancels it before dissipation is estimated. -/
theorem hasDerivWithinAt_movingMetric_of_stretch_cancellation
    {J : Set ℝ} {t : ℝ} {F : ℝ → E →L[ℝ] E} {F' : E →L[ℝ] E}
    {z : ℝ → E} {S : E →L[ℝ] E} {f : E}
    (hF : HasDerivWithinAt F F' J t)
    (hz : HasDerivWithinAt z (S (z t) + f) J t)
    (hcancel : F' (z t) + F t (S (z t)) = 0) :
    HasDerivWithinAt (fun s => F s (z s)) (F t f) J t := by
  have h := hF.clm_apply hz
  convert h using 1
  rw [map_add]
  rw [← add_assoc, hcancel, zero_add]

/-- The exact cancellation yields annular-style exponential decay in
    the moving metric whenever the remaining work is dissipative. -/
theorem norm_movingMetric_le_exp_of_stretch_cancellation
    {T κ : ℝ} (hT : 0 ≤ T) (F F' S : ℝ → E →L[ℝ] E) (z f : ℝ → E)
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F (F' t) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (S t (z t) + f t) (Icc 0 T) t)
    (hcancel : ∀ t ∈ Icc 0 T, F' t (z t) + F t (S t (z t)) = 0)
    (hdiss : ∀ t ∈ Icc 0 T,
      ⟪F t (z t), F t (f t)⟫_ℝ ≤ -κ * ‖F t (z t)‖ ^ 2) :
    ∀ t ∈ Icc 0 T, ‖F t (z t)‖ ≤ Real.exp (-κ * t) * ‖F 0 (z 0)‖ := by
  apply norm_le_exp_of_hasDerivWithinAt_growth hT
    (y := fun t => F t (z t)) (f := fun t => F t (f t))
  · intro t ht
    exact hasDerivWithinAt_movingMetric_of_stretch_cancellation (hF t ht) (hz t ht) (hcancel t ht)
  · exact hdiss

end NavierStokes
