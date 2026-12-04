import HilbertBackwardInvariant
import HilbertMovingMetricBackward

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 4000000 in
/-- The projected adjoint exists without Euclidean coercivity. A moving
    metric cancellation and a gap on the projected range give its decay
    and square estimate. -/
theorem exists_backward_padded_adjoint_with_movingMetric
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (Q : E →L[ℝ] E) (hQadj : Q.adjoint = Q) (hQidem : ∀ x, Q (Q x) = Q x)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b)) (padding : ℝ)
    (F F' S : ℝ → E →L[ℝ] E)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt F (F' t) (Icc a b) t)
    (hcancel : ∀ t ∈ Icc a b, ∀ x, Q x = x → F' t x + F t (S t x) = 0)
    (hgap : ∀ t ∈ Icc a b, ∀ x, Q x = x →
      κ * ‖F t x‖ ^ 2 ≤
        ⟪F t x, F t ((hilbertPaddedGalerkinOperator Q (A t) padding).adjoint x - S t x)⟫_ℝ)
    (φ : E) (hφ : Q φ = φ) :
    ∃ z : ℝ → E, z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z
        ((hilbertPaddedGalerkinOperator Q (A t) padding).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, Q (z t) = z t) ∧
      (∀ t ∈ Icc a b, ‖F t (z t)‖ ≤ Real.exp (-κ * (b - t)) * ‖F b φ‖) ∧
      (∫ t in a..b, ‖F t (z t)‖ ^ 2) ≤ ‖F b φ‖ ^ 2 / (2 * κ) := by
  obtain ⟨z, hterm, hz, hfixed⟩ :=
    exists_backward_padded_hilbert_adjoint hab Q hQadj hQidem A hA padding φ hφ
  let f (t : ℝ) := (hilbertPaddedGalerkinOperator Q (A t) padding).adjoint (z t) - S t (z t)
  have hz' (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt z (S t (z t) + f t) (Icc a b) t := by
    convert hz t ht using 1 <;> dsimp only [f] <;> abel
  have hcancel' (t : ℝ) (ht : t ∈ Icc a b) :
      F' t (z t) + F t (S t (z t)) = 0 := hcancel t ht (z t) (hfixed t ht)
  have hgap' (t : ℝ) (ht : t ∈ Icc a b) :
      κ * ‖F t (z t)‖ ^ 2 ≤ ⟪F t (z t), F t (f t)⟫_ℝ :=
    hgap t ht (z t) (hfixed t ht)
  obtain ⟨hdecay, hsquare⟩ := movingMetric_backward_decay_and_square hab hκ F F' S z f hF hz' hcancel' hgap'
  refine ⟨z, hterm, hz, hfixed, ?_, ?_⟩
  · simpa only [hterm] using hdecay
  · simpa only [hterm] using hsquare

end NavierStokes
