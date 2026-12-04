import PeriodicAffineFiniteFamilySourceParent
import AffineCutoffExhaustion

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- A smooth nonzero cutoff can be supported inside any positive ball. -/
theorem exists_smooth_cutoff_inside_ball {radius : ℝ} (hR : 0 < radius) :
    ∃ χ : Space → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ χ 0 = 1 ∧
      (∀ x, |χ x| ≤ 1) ∧ (∀ x, χ x ≠ 0 → ‖x‖ ≤ radius) := by
  obtain ⟨χ₀, _, hχ₀, hcompact, _, hbound, hone, _⟩ := exists_affine_energy_cutoff
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn continuous_id.continuousOn
  let C := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let k := C / radius
  have hk : 0 < k := div_pos hC hR
  let χ (x : Space) := χ₀ (k • x)
  have hχ : ContDiff ℝ ∞ χ := by
    change ContDiff ℝ ∞ (fun x : Space => χ₀ (k • x))
    have hmul : ContDiff ℝ ∞ (fun x : Space => k • x) :=
      (k • ContinuousLinearMap.id ℝ Space).contDiff
    exact hχ₀.comp hmul
  have hzero : χ 0 = 1 := by simpa [χ] using hone 0 (by simp)
  have hsupp (x : Space) (hx : χ x ≠ 0) : ‖x‖ ≤ radius := by
    have hx' : k • x ∈ tsupport χ₀ := subset_closure hx
    have hnorm : ‖k • x‖ ≤ C := (hB _ hx').trans (le_max_right _ _)
    rw [norm_smul, Real.norm_of_nonneg hk.le] at hnorm
    have hkR : k * radius = C := by dsimp only [k]; field_simp
    exact le_of_mul_le_mul_left (hnorm.trans_eq hkR.symm) hk
  have hts : tsupport χ ⊆ Metric.closedBall (0 : Space) radius := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hsupp x hx
  have hcompactχ : HasCompactSupport χ := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport χ) hts
  exact ⟨χ, hχ, hcompactχ, hzero, fun x => hbound (k • x), hsupp⟩

set_option maxHeartbeats 1500000 in
/-- A continuous center admits a compactly supported smooth spatial
    cutoff with jointly continuous spatial derivative. -/
theorem FloorTaylorChart.exists_smooth_of_center {r s radius : ℝ}
    (hR : 0 < radius) (center : ℝ → Space) (hc : ContinuousOn center (Icc r s)) :
    ∃ chart : FloorTaylorChart r s radius, chart.center = center ∧
      (∀ t, ContDiff ℝ ∞ (fun x => chart.cutoff (t, x))) ∧
      ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2)
        (Icc r s ×ˢ (univ : Set Space)) ∧
      (∀ t, chart.cutoff (t, center t) = 1) := by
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
  refine ⟨chart, rfl, hsmooth, ?_, fun t => ?_⟩
  · simp_rw [hderiv]
    exact (hχ.continuous_fderiv (by simp)).comp_continuousOn hshift
  · simpa only [chart, cutoff, sub_self] using hzero

end NavierStokes
