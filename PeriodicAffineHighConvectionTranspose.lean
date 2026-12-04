import AffineTransportWork

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- A divergence-free high-frequency velocity transfers the derivative
    of the one-form to the compactly supported cutoff test. -/
theorem integral_cutoff_highConvection_transpose
    {χ : Space → ℝ} {W Ψ v : Space → Space}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (hW : ContDiff ℝ 1 W) (hΨ : ContDiff ℝ 1 Ψ) (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ x, spatialDivergence v x = 0) :
    (∫ x, dotVelocity (Ψ x) (-(χ x • fderiv ℝ W x (v x)))) =
      ∫ x, dotVelocity (fderiv ℝ (fun y => χ y • Ψ y) x (v x)) (W x) := by
  let test (x : Space) := χ x • Ψ x
  have htest : ContDiff ℝ 1 test := hχ.smul hΨ
  have htestc : HasCompactSupport test := hc.smul_right
  have hwork := integral_dotVelocity_transport_eq_neg_of_divergence_zero hW htest hv htestc hdiv
  have hpair (x : Space) : dotVelocity (Ψ x) (-(χ x • fderiv ℝ W x (v x))) =
      -dotVelocity (test x) (fderiv ℝ W x (v x)) := by
    simp [test, dotVelocity, Finset.sum_neg_distrib, mul_assoc, mul_comm, mul_left_comm]
  calc
    _ = ∫ x, -dotVelocity (test x) (fderiv ℝ W x (v x)) :=
      integral_congr_ae (Filter.Eventually.of_forall hpair)
    _ = -(∫ x, dotVelocity (test x) (fderiv ℝ W x (v x))) := integral_neg _
    _ = -(-(∫ x, dotVelocity (fderiv ℝ test x (v x)) (W x))) := congrArg Neg.neg hwork
    _ = _ := neg_neg _

end NavierStokes
