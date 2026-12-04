import PeriodicFloorTaylorQueue
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

private noncomputable def floorTaylorUnitBump : ContDiffBump (0 : V) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem contDiff_floorTaylorUnitBump : ContDiff ℝ ∞ (floorTaylorUnitBump : V → ℝ) :=
  floorTaylorUnitBump.contDiff

private noncomputable def floorTaylorBumpLinear (radius : ℝ) : Space →L[ℝ] V :=
  radius⁻¹ • (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap

private noncomputable def floorTaylorBumpArgument (radius : ℝ) (center : ℝ → Space)
    (z : ℝ × Space) : V := floorTaylorBumpLinear radius (z.2 - center z.1)

private theorem continuousOn_floorTaylorBumpArgument {r s radius : ℝ} {center : ℝ → Space}
    (hc : ContinuousOn center (Icc r s)) :
    ContinuousOn (floorTaylorBumpArgument radius center) (Icc r s ×ˢ univ) :=
  (floorTaylorBumpLinear radius).continuous.comp_continuousOn
    (continuous_snd.continuousOn.sub (hc.comp continuous_fst.continuousOn fun _ hz => hz.1))

private theorem norm_floorTaylorBumpArgument_support {radius : ℝ} (hR : 0 < radius)
    (center : ℝ → Space) (t : ℝ) (x : Space)
    (hx : floorTaylorUnitBump (floorTaylorBumpArgument radius center (t, x)) ≠ 0) :
    ‖x - center t‖ ≤ radius := by
  let y := (EuclideanSpace.equiv (Fin 3) ℝ).symm (x - center t)
  have hmem : floorTaylorBumpArgument radius center (t, x) ∈ Function.support floorTaylorUnitBump := hx
  rw [floorTaylorUnitBump.support_eq] at hmem
  have hnorm : ‖radius⁻¹ • y‖ < 1 := by
    simpa only [floorTaylorUnitBump, Metric.mem_ball, dist_zero_right] using hmem
  have hscaled : ‖y‖ ≤ radius := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul] at hnorm
    exact (by simpa only [one_mul] using (div_lt_iff₀ hR).mp hnorm : ‖y‖ < radius).le
  have hxy : ‖x - center t‖ ≤ ‖y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i => PiLp.norm_apply_le y i
  exact hxy.trans hscaled

/-- A moving Taylor chart with smooth spatial cutoff inside the
    prescribed radius. The center only needs to be continuous in time. -/
noncomputable def FloorTaylorChart.of_smooth_center {r s radius : ℝ} (hR : 0 < radius)
    (center : ℝ → Space) (hc : ContinuousOn center (Icc r s)) : FloorTaylorChart r s radius := by
  let χ (z : ℝ × Space) := floorTaylorUnitBump (floorTaylorBumpArgument radius center z)
  have hχ : ContinuousOn χ (Icc r s ×ˢ univ) :=
    contDiff_floorTaylorUnitBump.continuous.comp_continuousOn (continuousOn_floorTaylorBumpArgument hc)
  refine ⟨center, hc, χ, hχ, ?_, ?_, fun t _ x _ => norm_floorTaylorBumpArgument_support hR center t x⟩
  · obtain ⟨bound, hbound⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨Metric.closedBall 0 (radius + bound), isCompact_closedBall _ _, fun t ht x hx => ?_⟩
    by_contra hnonzero
    apply hx
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x‖ = ‖(x - center t) + center t‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - center t‖ + ‖center t‖ := norm_add_le _ _
      _ ≤ radius + bound := add_le_add (norm_floorTaylorBumpArgument_support hR center t x hnonzero) (hbound t ht)
  · intro t _ x _
    exact (abs_of_nonneg floorTaylorUnitBump.nonneg).trans_le floorTaylorUnitBump.le_one

theorem FloorTaylorChart.abs_smooth_center_cutoff_le_one {r s radius : ℝ} (hR : 0 < radius)
    (center : ℝ → Space) (hc : ContinuousOn center (Icc r s)) (t : ℝ) (x : Space) :
    |(of_smooth_center hR center hc).cutoff (t, x)| ≤ 1 :=
  (abs_of_nonneg floorTaylorUnitBump.nonneg).trans_le floorTaylorUnitBump.le_one

theorem FloorTaylorChart.norm_sub_center_le_of_smooth_cutoff_ne_zero {r s radius : ℝ} (hR : 0 < radius)
    (center : ℝ → Space) (hc : ContinuousOn center (Icc r s)) (t : ℝ) (x : Space)
    (hx : (of_smooth_center hR center hc).cutoff (t, x) ≠ 0) : ‖x - center t‖ ≤ radius :=
  norm_floorTaylorBumpArgument_support hR center t x hx

theorem FloorTaylorChart.contDiff_of_smooth_center_cutoff {r s radius : ℝ} (hR : 0 < radius)
    (center : ℝ → Space) (hc : ContinuousOn center (Icc r s)) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => (of_smooth_center hR center hc).cutoff (t, x)) := by
  have hshift : ContDiff ℝ ∞ (fun x : Space => x - center t) := contDiff_id.sub contDiff_const
  exact contDiff_floorTaylorUnitBump.comp ((floorTaylorBumpLinear radius).contDiff.comp hshift)

private theorem fderiv_floorTaylorBump (radius : ℝ) (center : ℝ → Space) (t : ℝ) (x : Space) :
    fderiv ℝ (fun y => floorTaylorUnitBump (floorTaylorBumpArgument radius center (t, y))) x =
      (fderiv ℝ floorTaylorUnitBump (floorTaylorBumpArgument radius center (t, x))).comp
        (floorTaylorBumpLinear radius) := by
  have harg : HasFDerivAt (fun y => floorTaylorBumpArgument radius center (t, y))
      (floorTaylorBumpLinear radius) x := by
    simpa only [ContinuousLinearMap.comp_id] using
      (floorTaylorBumpLinear radius).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (center t))
  exact ((contDiff_floorTaylorUnitBump.differentiable (by simp) _).hasFDerivAt.comp x harg).fderiv

theorem FloorTaylorChart.continuousOn_of_smooth_center_fderiv {r s radius : ℝ} (hR : 0 < radius)
    (center : ℝ → Space) (hc : ContinuousOn center (Icc r s)) :
    ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => (of_smooth_center hR center hc).cutoff (z.1, x)) z.2)
      (Icc r s ×ˢ univ) := by
  have hb : Continuous (fderiv ℝ (floorTaylorUnitBump : V → ℝ)) :=
    contDiff_floorTaylorUnitBump.continuous_fderiv (by simp)
  exact ((hb.comp_continuousOn (continuousOn_floorTaylorBumpArgument hc)).clm_comp continuousOn_const).congr
    (fun z _ => fderiv_floorTaylorBump radius center z.1 z.2)

/-- The spatial derivative of the chosen cutoff scales with the inverse
    radius, uniformly over moving centers and chart intervals. -/
theorem FloorTaylorChart.exists_smooth_center_fderiv_bound :
    ∃ Q ≥ (0 : ℝ), ∀ {r s radius : ℝ} (hR : 0 < radius) (center : ℝ → Space)
      (hc : ContinuousOn center (Icc r s)) (t : ℝ) (x : Space),
      ‖fderiv ℝ (fun y => (of_smooth_center hR center hc).cutoff (t, y)) x‖ ≤ Q * radius⁻¹ := by
  have hb : Continuous (fderiv ℝ (floorTaylorUnitBump : V → ℝ)) :=
    contDiff_floorTaylorUnitBump.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := floorTaylorUnitBump.hasCompactSupport.exists_bound_of_continuousOn hb.continuousOn
  let E := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let Q := max C 0 * ‖E‖
  refine ⟨Q, by dsimp only [Q]; positivity, ?_⟩
  intro r s radius hR center hc t x
  let y := floorTaylorBumpArgument radius center (t, x)
  have hbound : ‖fderiv ℝ (floorTaylorUnitBump : V → ℝ) y‖ ≤ max C 0 := by
    by_cases hy : y ∈ tsupport (floorTaylorUnitBump : V → ℝ)
    · exact (hC y hy).trans (le_max_left _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hy, norm_zero]
      exact le_max_right _ _
  change ‖fderiv ℝ (fun x => floorTaylorUnitBump (floorTaylorBumpArgument radius center (t, x))) x‖ ≤ _
  rw [fderiv_floorTaylorBump]
  calc
    _ ≤ ‖fderiv ℝ (floorTaylorUnitBump : V → ℝ) y‖ * ‖floorTaylorBumpLinear radius‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ max C 0 * ‖floorTaylorBumpLinear radius‖ :=
      mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    _ = Q * radius⁻¹ := by
      change _ * ‖radius⁻¹ • E‖ = _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      dsimp only [Q]
      ring

end NavierStokes
