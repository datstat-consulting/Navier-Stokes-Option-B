import PeriodicSmoothTaylorChart

open MeasureTheory Set

namespace NavierStokes

/-- A compactly supported moving chart cutoff with jointly continuous
    spatial derivative has uniform global C¹ bounds on its time window. -/
theorem FloorTaylorChart.exists_uniform_cutoff_C1_bounds {r s radius : ℝ}
    (chart : FloorTaylorChart r s radius)
    (hDχ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2)
      (Icc r s ×ˢ (univ : Set Space))) :
    ∃ Q₀ ≥ (0 : ℝ), ∃ Q₁ ≥ (0 : ℝ),
      (∀ t ∈ Icc r s, ∀ x, |chart.cutoff (t, x)| ≤ Q₀) ∧
      (∀ t ∈ Icc r s, ∀ x, ‖fderiv ℝ (fun y => chart.cutoff (t, y)) x‖ ≤ Q₁) := by
  obtain ⟨K, hK, hzero⟩ := chart.cutoffCompact
  have hsub : Icc r s ×ˢ K ⊆ Icc r s ×ˢ (univ : Set Space) :=
    Set.prod_mono Subset.rfl (subset_univ _)
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (chart.cutoffContinuous.mono hsub)
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (hDχ.mono hsub)
  refine ⟨max 0 B₀, le_max_left _ _, max 0 B₁, le_max_left _ _, ?_, ?_⟩
  · intro t ht x
    by_cases hx : x ∈ K
    · have hb : |chart.cutoff (t, x)| ≤ B₀ := by
        simpa only [Real.norm_eq_abs] using hB₀ (t, x) ⟨ht, hx⟩
      exact hb.trans (le_max_right _ _)
    · rw [hzero t ht x hx, abs_zero]
      exact le_max_left _ _
  · intro t ht x
    by_cases hx : x ∈ K
    · exact (hB₁ (t, x) ⟨ht, hx⟩).trans (le_max_right _ _)
    · have hsupp : tsupport (fun y => chart.cutoff (t, y)) ⊆ K := by
        apply closure_minimal _ hK.isClosed
        intro y hy
        by_contra hyK
        exact hy (hzero t ht y hyK)
      have hx' : x ∉ tsupport (fun y => chart.cutoff (t, y)) := fun h => hx (hsupp h)
      rw [fderiv_of_notMem_tsupport ℝ hx', norm_zero]
      exact le_max_left _ _

end NavierStokes
