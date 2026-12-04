import PeriodicAffineUniformForcedFixedHorizon

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace ENNReal FourierTransform Topology

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {T ν r : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 12000000 in
/-- Fix the forced-test norm budget and saturated source stage before
    selecting one positive window on which the two-subfloor contribution
    cannot carry the required bundle charge. -/
theorem exists_uniform_forced_cutoff_stage_shortWindow
    {K : Set V} (hK : IsCompact K) {radius E M η horizon charge : ℝ}
    (hradius : 0 ≤ radius) (hball : K ⊆ Metric.closedBall (0 : V) radius)
    (hE : 0 ≤ E) (hM : 0 ≤ M) (hη : 0 ≤ η) (hhorizon : 0 < horizon)
    (hν : 0 < ν) (hrreg : r ∈ Ico 0 T) (hcharge : 0 < charge)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ cap > (0 : ℝ), ∃ sourceC ≥ (0 : ℝ), CutoffAdjointHighSourceBound K E χ sourceC ∧
      ∃ bound > (0 : ℝ), HighFirstRegisteredStageWithFloor hu r charge bound ∧
      ∃ length ∈ Ioc 0 horizon,
        ∀ duration ∈ Icc 0 length,
          (1 + Real.exp ((M + 1) * duration) * (η * Real.sqrt duration) ≤ cap) ∧
          sourceC * (cap ^ 2 * duration) ≤ bound ^ 2 ∧
          (cellEnergy 0 u₀) ^ 2 / (4096 : ℝ) ^ 2 * duration < (charge / (4 * bound)) ^ 2 / 2 := by
  obtain ⟨cap, hcap, sourceC, hsourceC, hsource, bound, hbound, hstage, hwindow⟩ :=
    exists_uniform_forced_cutoff_stage_fixedHorizon (hu := hu) hK hradius hball hE hM hη hhorizon.le
      hν hrreg hcharge χ hχ hc
  let d := charge / (4 * bound)
  let C := (cellEnergy 0 u₀) ^ 2 / (4096 : ℝ) ^ 2
  let length := min horizon ((d ^ 2 / 2) / (C + 1))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hden : 0 < C + 1 := by linarith
  have hlength : length ∈ Ioc 0 horizon :=
    ⟨lt_min hhorizon (div_pos (by positivity) hden), min_le_left _ _⟩
  refine ⟨cap, hcap, sourceC, hsourceC, hsource, bound, hbound, hstage, length, hlength, ?_⟩
  intro duration hduration
  obtain ⟨hcapDuration, hbudget⟩ := hwindow duration ⟨hduration.1, hduration.2.trans hlength.2⟩
  refine ⟨hcapDuration, hbudget, ?_⟩
  change C * duration < d ^ 2 / 2
  have hduration' := hduration.2.trans (min_le_right horizon ((d ^ 2 / 2) / (C + 1)))
  have hCmul : C * duration ≤ C * ((d ^ 2 / 2) / (C + 1)) :=
    mul_le_mul_of_nonneg_left hduration' hC
  apply hCmul.trans_lt
  rw [← mul_div_assoc, div_lt_iff₀ hden]
  nlinarith only [sq_pos_of_pos hd]

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
