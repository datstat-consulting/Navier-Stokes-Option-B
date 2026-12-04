import AffinePacketRepresentativeDerivative
import AffinePacketRepresentativePointwise
import PeriodicAffineComplexMovingWeak

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

/-- The product rule bounds the derivative of a real scalar cutoff
    times a vector field. -/
theorem norm_fderiv_real_smul_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : X → ℝ} {f : X → Y} {x : X} (ha : DifferentiableAt ℝ a x)
    (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y => a y • f y) x‖ ≤
      ‖a x‖ * ‖fderiv ℝ f x‖ + ‖fderiv ℝ a x‖ * ‖f x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖fderiv ℝ (a • f) x v‖ ≤ _
  rw [fderiv_smul ha hf]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  calc
    _ ≤ ‖a x‖ * ‖fderiv ℝ f x v‖ + ‖fderiv ℝ a x v‖ * ‖f x‖ := by
      simpa only [norm_smul] using norm_add_le (a x • fderiv ℝ f x v) (fderiv ℝ a x v • f x)
    _ ≤ ‖a x‖ * (‖fderiv ℝ f x‖ * ‖v‖) + (‖fderiv ℝ a x‖ * ‖v‖) * ‖f x‖ := by
      gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

end NavierStokes
