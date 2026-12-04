import HilbertPaddedGalerkin
import HilbertAdjointTerminalConvergence

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3000000 in
/-- Padded self-adjoint Galerkin compressions with projected terminal
    packets converge to the full backward adjoint detector. -/
theorem tendstoUniformlyOn_paddedGalerkin_adjoints_projected_terminal
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (Q : ℕ → E →L[ℝ] E) {M : ℝ≥0}
    (hM : ∀ n, ‖Q n‖ ≤ (M : ℝ)) (hQ : ∀ z, Tendsto (fun n => Q n z) atTop (𝓝 z))
    (hQadj : ∀ n, (Q n).adjoint = Q n)
    (hQidem : ∀ n x, Q n (Q n x) = Q n x)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hAcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ)
    (z : ℝ → E) (w : ℕ → ℝ → E) (φ : E)
    (hzterm : z b = φ) (hwterm : ∀ n, w n b = Q n φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
      ((hilbertPaddedGalerkinOperator (Q n) (A t) κ).adjoint (w n t)) (Icc a b) t) :
    TendstoUniformlyOn w z atTop (Icc a b) := by
  have hB (n : ℕ) :
      ContinuousOn (fun t => hilbertPaddedGalerkinOperator (Q n) (A t) κ) (Icc a b) := by
    exact (continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)).add continuousOn_const
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have herror := tendstoUniformlyOn_paddedGalerkin_adjoint_error Q hM hQ hQadj A hA κ z hzc
  have hcoercive (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : E) :
      κ * ‖x‖ ^ 2 ≤ ⟪x, hilbertPaddedGalerkinOperator (Q n) (A t) κ x⟫_ℝ :=
    hilbertPaddedGalerkinOperator_coercive (Q n) (A t) κ (hQadj n) (hQidem n) (hAcoercive t ht) x
  exact tendstoUniformlyOn_hilbert_adjoints_of_trajectory_and_terminal hab hκ A
    (fun n t => hilbertPaddedGalerkinOperator (Q n) (A t) κ) hA hB hcoercive
    z w φ (fun n => Q n φ) hzterm hwterm (hQ φ) hz hw herror

end NavierStokes
