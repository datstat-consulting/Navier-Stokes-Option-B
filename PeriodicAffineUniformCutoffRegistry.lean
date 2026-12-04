import PeriodicAffineCutoffUniformSource
import PeriodicHighFirstInputSourceRegistry

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap

set_option synthInstance.maxHeartbeats 1000000

/-- Choose the source bound and the finite physical registry once for all
    unit terminal tests in the fixed band and affine frame class. -/
theorem SolvesOn.exists_uniform_cutoffHighInput_registry
    {K : Set V} (hK : IsCompact K) {r E κ T ν horizon charge : ℝ}
    (hr : 0 ≤ r) (hball : K ⊆ Metric.closedBall (0 : V) r) (hE : 0 ≤ E) (hκ : 0 < κ)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hhorizon : horizon < T) (hcharge : 0 < charge) :
    let C₀ := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
    ∃ sourceC ≥ (0 : ℝ), CutoffAdjointHighSourceBound K E χ sourceC ∧
      ∃ bound > (0 : ℝ), sourceC * (C₀ ^ 2 / (2 * κ)) ≤ bound ^ 2 ∧
      ∃ J : Finset OwnershipSpatialSourceIndex,
        UnrestrictedPhysicalL2SourceCoverage hu horizon charge bound J ∧
        SupportedPhysicalL2SourceCoverage hu horizon charge bound J ∧
        HighFirstInputPhysicalL2SourceCoverage hu horizon charge bound J := by
  intro C₀
  obtain ⟨sourceC, hC, hsource⟩ := exists_cutoffAdjointHighSourceBound hK hr hball hE χ hχ hc
  let N := sourceC * (C₀ ^ 2 / (2 * κ))
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  let bound := 1 + Real.sqrt N
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  have hbudget : N ≤ bound ^ 2 := by
    have hsq := Real.sq_sqrt hN
    have hsqrt := Real.sqrt_nonneg N
    dsimp only [bound]
    nlinarith
  obtain ⟨J, hfull, hsupported, hhigh⟩ :=
    hu.exists_highFirstInputPhysicalSourceCoverage hhorizon hcharge hbound
  exact ⟨sourceC, hC, hsource, bound, hbound, hbudget, J, hfull, hsupported, hhigh⟩

end NavierStokes
