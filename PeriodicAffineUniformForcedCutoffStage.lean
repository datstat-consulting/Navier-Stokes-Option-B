import PeriodicAffineUniformCutoffParentFloorStage
import UniformIntervalSquareBudget

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical ContDiff ENNReal FourierTransform Topology

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 12000000 in
/-- A common cutoff-source bound and norm budget for bounded forced
    adjoints are fixed before the saturated parent registry and its tests. -/
theorem exists_uniform_cutoff_forced_highFirst_stage_with_parent_floor
    {K : Set V} (hK : IsCompact K) {radius E Z duration charge : ℝ}
    (hradius : 0 ≤ radius) (hball : K ⊆ Metric.closedBall (0 : V) radius)
    (hE : 0 ≤ E) (hZ : 0 ≤ Z) (hduration : 0 ≤ duration)
    (hν : 0 < ν) (hrreg : r ∈ Ico 0 T) (hcharge : 0 < charge)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ sourceC ≥ (0 : ℝ), CutoffAdjointHighSourceBound K E χ sourceC ∧
      ∃ bound > (0 : ℝ), sourceC * (Z ^ 2 * duration) ≤ bound ^ 2 ∧
        HighFirstRegisteredStageWithFloor hu r charge bound := by
  obtain ⟨sourceC, hC, hsource⟩ := exists_cutoffAdjointHighSourceBound hK hradius hball hE χ hχ hc
  let N := sourceC * (Z ^ 2 * duration)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  let bound := 1 + Real.sqrt N
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  have hbudget : N ≤ bound ^ 2 := by
    have hsq := Real.sq_sqrt hN
    have hsqrt := Real.sqrt_nonneg N
    dsimp only [bound]
    nlinarith
  exact ⟨sourceC, hC, hsource, bound, hbound, hbudget,
    exists_recurrent_highFirst_source_stage_history_with_parent_floor (hu := hu) hν hrreg hcharge hbound⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
