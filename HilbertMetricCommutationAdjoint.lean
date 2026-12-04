import HilbertProjectedMetricGap
import HilbertMovingProjectedAdjoint

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 4000000 in
/-- The unprojected metric gap is enough for backward annular decay when
    the projection commutes with the metric and preserves the stretch. -/
theorem exists_backward_padded_adjoint_of_unprojected_metric_gap
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (Q : E →L[ℝ] E) (hQadj : Q.adjoint = Q) (hQidem : ∀ x, Q (Q x) = Q x)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b)) (padding : ℝ)
    (F F' S : ℝ → E →L[ℝ] E)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt F (F' t) (Icc a b) t)
    (hcancel : ∀ t ∈ Icc a b, ∀ x, Q x = x → F' t x + F t (S t x) = 0)
    (hQF : ∀ t ∈ Icc a b, ∀ x, Q (F t x) = F t (Q x))
    (hS : ∀ t ∈ Icc a b, ∀ x, Q x = x → Q (S t x) = S t x)
    (hgap : ∀ t ∈ Icc a b, ∀ x, Q x = x →
      κ * ‖F t x‖ ^ 2 ≤ ⟪F t x, F t ((A t).adjoint x - S t x)⟫_ℝ)
    (φ : E) (hφ : Q φ = φ) :
    ∃ z : ℝ → E, z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z
        ((hilbertPaddedGalerkinOperator Q (A t) padding).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, Q (z t) = z t) ∧
      (∀ t ∈ Icc a b, ‖F t (z t)‖ ≤ Real.exp (-κ * (b - t)) * ‖F b φ‖) ∧
      (∫ t in a..b, ‖F t (z t)‖ ^ 2) ≤ ‖F b φ‖ ^ 2 / (2 * κ) := by
  apply exists_backward_padded_adjoint_with_movingMetric hab hκ Q hQadj hQidem
    A hA padding F F' S hF hcancel ?_ φ hφ
  intro t ht x hx
  exact projected_metric_gap_of_commutation Q (A t) (F t) (S t) padding κ hQadj
    (hQF t ht) (hS t ht) (hgap t ht) x hx

end NavierStokes
