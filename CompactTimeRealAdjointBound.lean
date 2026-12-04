import AffineMetricLeakageTime

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- A continuous operator path on a compact time set has a single bound
    for all applications of its Hilbert adjoints. -/
theorem exists_compactTime_realAdjoint_apply_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {I : Set ℝ} (hI : IsCompact I) (T : ℝ → H →L[ℝ] H) (hT : ContinuousOn T I) :
    ∃ A ≥ (0 : ℝ), ∀ t ∈ I, ∀ v : H, ‖(T t).adjoint v‖ ≤ A * ‖v‖ := by
  have hTa : ContinuousOn (fun t => (T t).adjoint) I :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hT
  obtain ⟨B, hB⟩ := hI.exists_bound_of_continuousOn hTa
  refine ⟨1 + |B|, by positivity, ?_⟩
  intro t ht v
  have hBA : B ≤ 1 + |B| := by linarith [le_abs_self B]
  exact ((T t).adjoint.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hB t ht).trans hBA) (norm_nonneg _))

end NavierStokes
