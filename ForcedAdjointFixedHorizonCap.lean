import HilbertForcedInvariantFamily

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- A common coefficient bound and fixed maximum normalized window give
    one forced-adjoint cap for every shorter window. -/
theorem forcedAdjoint_cap_le_fixedHorizon
    {M η duration horizon : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hduration : 0 ≤ duration) (hwindow : duration ≤ horizon) :
    1 + Real.exp ((M + 1) * duration) * (η * Real.sqrt duration) ≤
      1 + Real.exp ((M + 1) * horizon) * (η * Real.sqrt horizon) := by
  have hfactor : 0 ≤ M + 1 := by linarith
  have hexp : Real.exp ((M + 1) * duration) ≤ Real.exp ((M + 1) * horizon) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwindow hfactor)
  have hsqrt : Real.sqrt duration ≤ Real.sqrt horizon := Real.sqrt_le_sqrt hwindow
  have hproduct : η * Real.sqrt duration ≤ η * Real.sqrt horizon :=
    mul_le_mul_of_nonneg_left hsqrt hη
  have hprod := mul_le_mul hexp hproduct (mul_nonneg hη (Real.sqrt_nonneg duration))
    (Real.exp_pos _).le
  linarith only [hprod]

/-- The fixed-horizon cap is positive and works for every admissible
    normalized duration, before a particular root or terminal is chosen. -/
theorem exists_forcedAdjoint_fixedHorizon_cap
    {M η horizon : ℝ} (hM : 0 ≤ M) (hη : 0 ≤ η) (hhorizon : 0 ≤ horizon) :
    ∃ cap > (0 : ℝ), ∀ duration ∈ Icc 0 horizon,
      1 + Real.exp ((M + 1) * duration) * (η * Real.sqrt duration) ≤ cap := by
  let cap := 1 + Real.exp ((M + 1) * horizon) * (η * Real.sqrt horizon)
  have hcap : 0 < cap := by dsimp only [cap]; positivity
  exact ⟨cap, hcap, fun duration hd => forcedAdjoint_cap_le_fixedHorizon hM hη hd.1 hd.2⟩

end NavierStokes
