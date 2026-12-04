import PeriodicLowCutoffStoppedDecay

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Real SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 6000000 in
/-- One regular-prefix constant controls the actual time-dependent
    cutoff Taylor drift and its cutoff divergence on an affine chart. -/
theorem SolvesOn.exists_uniform_periodicAffineCutoffDrift_bounds
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    {L I R K : ℝ} (hI : 0 ≤ I) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) :
    ∃ C ≥ (0 : ℝ), ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) →
      ∀ θ ∈ Icc (0 : ℝ) (4 / 5), ∀ {J : Set ℝ} (origin : ℝ)
        (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space),
      MapsTo (physicalTime scale origin) J (Ico 0 T) →
      (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ L ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ I) →
      let d := C * (scale : ℝ) ^ (-(1 / 5 : ℝ))
      0 ≤ d ∧ 0 ≤ 3 * (d * K) ∧
      (∀ t ∈ J, ∀ i y, |periodicLowCutoffTaylorCoefficients χ hχ hc scale ((scale : ℝ) ^ θ)
        (F t) (center t) (fun x => u (x, physicalTime scale origin t)) i y| ≤ d) ∧
      ∀ t ∈ J, ∀ y,
        |schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients χ hχ hc scale ((scale : ℝ) ^ θ)
          (F t) (center t) (fun x => u (x, physicalTime scale origin t))) y| ≤ 3 * (d * K) := by
  obtain ⟨C, hC, hdecay⟩ := hu.exists_periodicLowCutoffTaylorCoefficients_decay
    (L := L) hν hI hR hK χ hχ hc hχ₁ hχ' hsupp
  refine ⟨C, hC, ?_⟩
  intro scale hscale θ hθ J origin F center hclock hframe d
  have hd : 0 ≤ d := mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans hscale) _)
  refine ⟨hd, mul_nonneg (by norm_num) (mul_nonneg hd hK), ?_, ?_⟩
  · intro t ht
    exact (hdecay (physicalTime scale origin t) (hclock ht) scale hscale θ hθ (F t)
      (hframe t ht).1 (hframe t ht).2 (center t)).1
  · intro t ht
    exact (hdecay (physicalTime scale origin t) (hclock ht) scale hscale θ hθ (F t)
      (hframe t ht).1 (hframe t ht).2 (center t)).2

end NavierStokes
