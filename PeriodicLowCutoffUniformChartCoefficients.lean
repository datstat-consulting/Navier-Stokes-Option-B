import PeriodicLowCutoffStoppedDrift

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The stopped-chart Hessian estimate supplies one cutoff-coefficient
    bound on the whole regular interval. -/
theorem SolvesOn.periodicLowCutoff_coefficients_uniform_on_chart
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {H R K : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall (0 : V) R)
    (hessian : ∀ t ∈ Icc a b, ∀ y ∈ Metric.closedBall (0 : V) R,
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale (F t)
        (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t))) (center t))) y‖ ≤ H) :
    ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ H * R ^ 2 := by
  intro t ht
  exact (hu.periodicLowCutoffTaylorCoefficients_bounds_of_hessian (hclock ht) scale (F t) (center t)
    χ hχ hc hH hR hK hχ₁ hχ' hsupp (hessian t ht)).1

end NavierStokes
