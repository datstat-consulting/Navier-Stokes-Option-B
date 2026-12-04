import PeriodicLowCutoffStoppedDrift

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Real SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 5000000 in
/-- The periodic low-frequency cutoff drift and its cutoff divergence
    decay with the normalized Hessian on every fixed spatial core. -/
theorem SolvesOn.exists_periodicLowCutoffTaylorCoefficients_decay
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    {L I R K : ℝ} (hI : 0 ≤ I) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ scale : ℝˣ, 1 ≤ (scale : ℝ) →
      ∀ θ ∈ Icc (0 : ℝ) (4 / 5), ∀ e : Space ≃L[ℝ] Space,
      ‖e.toContinuousLinearMap‖ ≤ L → ‖e.symm.toContinuousLinearMap‖ ≤ I →
      ∀ x : Space,
        let q := periodicLowCutoffTaylorCoefficients χ hχ hc scale ((scale : ℝ) ^ θ)
          e x (fun z => u (z, t))
        (∀ i y, |q i y| ≤ C * (scale : ℝ) ^ (-(1 / 5 : ℝ))) ∧
        (∀ y, |schwartzDriftDivergence q y| ≤
          3 * ((C * (scale : ℝ) ^ (-(1 / 5 : ℝ))) * K)) := by
  obtain ⟨D, hD, hess⟩ := hu.exists_euclideanParabolicLowVelocity_hessian_decay (L := L) hν hI
  let C := D * R ^ 2
  refine ⟨C, mul_nonneg hD (sq_nonneg _), ?_⟩
  intro t ht scale hscale θ hθ e he heInv x q
  let η := (scale : ℝ) ^ (-(1 / 5 : ℝ))
  have hη : 0 ≤ η := Real.rpow_nonneg (zero_le_one.trans hscale) _
  have hh : ∀ y ∈ Metric.closedBall (0 : V) R,
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale e
        (periodicLowFrequencyVelocity ((scale : ℝ) ^ θ) (fun z => u (z, t))) x)) y‖ ≤ D * η := by
    intro y _
    exact hess t ht scale hscale θ hθ e he heInv x y
  obtain ⟨hbound, hdiv⟩ := hu.periodicLowCutoffTaylorCoefficients_bounds_of_hessian ht scale e x χ hχ hc
    (mul_nonneg hD hη) hR hK hχ₁ hχ' hsupp hh
  have heq : (D * η) * R ^ 2 = C * η := by dsimp only [C]; ring
  rw [heq] at hbound hdiv
  exact ⟨hbound, hdiv⟩

end NavierStokes
