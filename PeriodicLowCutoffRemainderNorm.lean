import AffineChartRemainderFrameBound
import PeriodicLowCutoffGradient

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

set_option maxHeartbeats 6000000 in
/-- The actual periodic low-frequency cutoff-gradient remainder has a
    uniform operator bound from the low-frequency Hessian, cutoff and
    affine frame bounds. -/
theorem periodicLowCutoff_chartGradientRemainder_norm_le
    {J : Set ℝ} {M origin H Rcut Kcut Ef Ei : ℝ}
    (hH : 0 ≤ H) (hR : 0 ≤ Rcut) (hK : 0 ≤ Kcut) (hEf : 0 ≤ Ef) (hEi : 0 ≤ Ei)
    (scale : ℝˣ) (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space) (u : Velocity)
    (hframe : ∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ Ef ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ Ei)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχ₁ : ∀ y, |χ y| ≤ 1) (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (e i)| ≤ Kcut)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rcut)
    (hessian : ∀ t ∈ J, ∀ y ∈ Metric.closedBall (0 : V) Rcut,
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale (F t)
        (periodicLowFrequencyVelocity M (fun z => u (z, physicalTime scale origin t)))
        (center t))) y‖ ≤ H) :
    let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun z => u (z, physicalTime scale origin t))
    let D := H * Rcut + Kcut * (H * Rcut ^ 2)
    let k := ‖complexAffineOperator‖
    let s := ‖spatialTranspose‖
    ∀ t ∈ J, ‖affineMetricChartDriftGradientStretch (F t) (ρ t)‖ ≤
      ((k * s) * Ef) * ((k * Ef) * ((9 * D) * ((k * Ei) * ((k * s) * Ei)))) := by
  intro ρ D k s t ht
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hgrad := periodicLowCutoffTaylorCoefficients_gradient_bound_of_hessian scale M (F t) (center t)
    (fun z => u (z, physicalTime scale origin t)) χ hχ hc hH hR hK hχ₁ hχ' hsupp (hessian t ht)
  exact norm_affineMetricChartDriftGradientStretch_le_of_frame_bounds (F t) (ρ t)
    hD hEf hEi hgrad (hframe t ht).1 (hframe t ht).2

end NavierStokes
