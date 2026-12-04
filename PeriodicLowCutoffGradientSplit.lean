import PeriodicLowCutoffGradient

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 5000000 in
/-- The derivative of the cutoff periodic remainder splits into the
    localized Jacobian and the cutoff-boundary contribution. -/
theorem periodicLowCutoffTaylorCoefficients_gradient_split
    (scale M : ℝ) (F : Space ≃L[ℝ] Space) (center : Space) (w : Space → Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (i j : Fin 3) (y : V) :
    let r (z : V) := chart.symm
      (parabolicAffineRemainderDrift scale F (periodicLowFrequencyVelocity M w) center (chart z))
    (∂ₛ (e i) (periodicLowCutoffTaylorCoefficients χ hχ hc scale M F center w j)) y =
      χ y * fderiv ℝ (fun z => r z j) y (e i) + r y j * fderiv ℝ χ y (e i) := by
  intro r
  let S := annularCutoffModes M
  let θ := periodicLowParameters S scale F center (velocityFourierCoeff w)
  let q (z : V) := affineTaylorDrift (periodicLowVelocityFromParameters S) (θ, z)
  have hq : q = r := funext (affineTaylorDrift_periodicLowParameters_eq scale M F center w)
  have hrsmooth : ContDiff ℝ ∞ r := hq ▸
    ((smooth_affineTaylorDrift (smooth_periodicLowVelocityFromParameters S)).comp
      (contDiff_const.prodMk contDiff_id))
  have hval : (periodicLowCutoffTaylorCoefficients χ hχ hc scale M F center w j : V → ℝ) =
      fun z => χ z * r z j := by
    funext z
    exact periodicLowCutoffTaylorCoefficients_apply χ hχ hc scale M F center w j z
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hval]
  have h := ((hχ.differentiable (by simp) y).hasFDerivAt).mul
    ((((EuclideanSpace.proj j).contDiff.comp hrsmooth).differentiable (by simp) y).hasFDerivAt)
  exact congrArg (fun L : V →L[ℝ] ℝ => L (e i)) h.fderiv

end NavierStokes
