import ForcedAdjointFixedHorizonCap
import PeriodicAffineUniformForcedCutoffStage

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
/-- One forced-adjoint cap and one cutoff-source budget work on every
    normalized window no longer than the fixed horizon. -/
theorem exists_uniform_forced_cutoff_stage_fixedHorizon
    {K : Set V} (hK : IsCompact K) {radius E M η horizon charge : ℝ}
    (hradius : 0 ≤ radius) (hball : K ⊆ Metric.closedBall (0 : V) radius)
    (hE : 0 ≤ E) (hM : 0 ≤ M) (hη : 0 ≤ η) (hhorizon : 0 ≤ horizon)
    (hν : 0 < ν) (hrreg : r ∈ Ico 0 T) (hcharge : 0 < charge)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ cap > (0 : ℝ), ∃ sourceC ≥ (0 : ℝ), CutoffAdjointHighSourceBound K E χ sourceC ∧
      ∃ bound > (0 : ℝ), HighFirstRegisteredStageWithFloor hu r charge bound ∧
        ∀ duration ∈ Icc 0 horizon,
          (1 + Real.exp ((M + 1) * duration) * (η * Real.sqrt duration) ≤ cap) ∧
          sourceC * (cap ^ 2 * duration) ≤ bound ^ 2 := by
  obtain ⟨cap, hcap, hcapAll⟩ := exists_forcedAdjoint_fixedHorizon_cap hM hη hhorizon
  obtain ⟨sourceC, hsourceC, hsource, bound, hbound, hbudget, hstage⟩ :=
    exists_uniform_cutoff_forced_highFirst_stage_with_parent_floor (hu := hu)
      hK hradius hball hE hcap.le hhorizon hν hrreg hcharge χ hχ hc
  refine ⟨cap, hcap, sourceC, hsourceC, hsource, bound, hbound, hstage, ?_⟩
  intro duration hduration
  refine ⟨hcapAll duration hduration, ?_⟩
  have hmul : cap ^ 2 * duration ≤ cap ^ 2 * horizon :=
    mul_le_mul_of_nonneg_left hduration.2 (sq_nonneg cap)
  exact (mul_le_mul_of_nonneg_left hmul hsourceC).trans hbudget

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
