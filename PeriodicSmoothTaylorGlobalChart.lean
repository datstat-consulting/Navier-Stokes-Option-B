import PeriodicSmoothTaylorChart

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 2000000 in
/-- A smooth moving Taylor chart can be chosen with its cutoff globally
    supported in the prescribed physical ball at every time. -/
theorem FloorTaylorChart.exists_smooth_global_of_center {r s radius : ℝ}
    (hR : 0 < radius) (center : ℝ → Space) (hc : ContinuousOn center (Icc r s)) :
    ∃ chart : FloorTaylorChart r s radius, chart.center = center ∧
      (∀ t, ContDiff ℝ ∞ (fun x => chart.cutoff (t, x))) ∧
      ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2)
        (Icc r s ×ˢ (univ : Set Space)) ∧
      (∀ t, chart.cutoff (t, center t) = 1) ∧
      (∀ t x, chart.cutoff (t, x) ≠ 0 → ‖x - center t‖ ≤ radius) := by
  obtain ⟨χ, hχ, _, hzero, hbound, hsupp⟩ := exists_smooth_cutoff_inside_ball hR
  let cutoff (z : ℝ × Space) := χ (z.2 - center z.1)
  have hc' : ContinuousOn (fun z : ℝ × Space => center z.1) (Icc r s ×ˢ (univ : Set Space)) :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hshift : ContinuousOn (fun z : ℝ × Space => z.2 - center z.1) (Icc r s ×ˢ (univ : Set Space)) :=
    continuous_snd.continuousOn.sub hc'
  have hcutoff : ContinuousOn cutoff (Icc r s ×ˢ (univ : Set Space)) := hχ.continuous.comp_continuousOn hshift
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hcompact : ∃ C : Set Space, IsCompact C ∧ ∀ t ∈ Icc r s, ∀ x ∉ C, cutoff (t, x) = 0 := by
    refine ⟨Metric.closedBall 0 (radius + B), isCompact_closedBall _ _, ?_⟩
    intro t ht x hx
    by_contra hn
    apply hx
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x‖ = ‖(x - center t) + center t‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - center t‖ + ‖center t‖ := norm_add_le _ _
      _ ≤ radius + B := add_le_add (hsupp _ hn) (hB t ht)
  let chart : FloorTaylorChart r s radius :=
    ⟨center, hc, cutoff, hcutoff, hcompact, fun t _ x _ => hbound _, fun t _ x _ h => hsupp _ h⟩
  have hsmooth (t : ℝ) : ContDiff ℝ ∞ (fun x => chart.cutoff (t, x)) := by
    change ContDiff ℝ ∞ (fun x : Space => χ (x - center t))
    exact hχ.comp (contDiff_id.sub contDiff_const)
  have hderiv (t : ℝ) (x : Space) :
      fderiv ℝ (fun y => chart.cutoff (t, y)) x = fderiv ℝ χ (x - center t) := by
    simpa only [chart, cutoff, sub_eq_add_neg] using (fderiv_comp_add_right (f := χ) (x := x) (-center t))
  refine ⟨chart, rfl, hsmooth, ?_, (fun t => ?_), ?_⟩
  · simp_rw [hderiv]
    exact (hχ.continuous_fderiv (by simp)).comp_continuousOn hshift
  · simpa only [chart, cutoff, sub_self] using hzero
  · intro t x hx
    exact hsupp (x - center t) hx

end NavierStokes
