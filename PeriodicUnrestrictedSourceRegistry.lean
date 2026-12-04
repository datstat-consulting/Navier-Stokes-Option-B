import PeriodicSourceProjectionSupport
import PeriodicCoreDynamicSaturation

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- One finite spatial packet list works for every bounded continuous source
    test on every subinterval of a regular prefix, without an input-support
    assumption on the test. -/
theorem SolvesOn.exists_unrestrictedPhysicalSource_packet_registry
    {T ν horizon charge bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hhorizon : horizon < T)
    (hcharge : 0 < charge) (hbound : 0 < bound) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ horizon →
    ∀ (G : ℝ → PhysicalPeriodicSource) (M : ℝ), 0 ≤ M →
      ContinuousOn G (Icc a b) → (∀ t ∈ Icc a b, ‖G t‖ ≤ M) →
      M * Real.sqrt (b - a) ≤ bound →
      charge ≤ |∫ t in Ioc a b, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ P, j.2 ∈ J) ∧ (charge / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu a b P := by
  classical
  let root := Real.sqrt (max 1 horizon)
  let ε := charge / (4 * (bound * root + 1))
  have hroot : 0 ≤ root := Real.sqrt_nonneg _
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨D, hD⟩ := hu.exists_prefix_physicalSourceFourierProjection hhorizon hε
  obtain ⟨J, hJ⟩ := hu.exists_spatialChargeRegistry_on_prefix hhorizon (half_pos hcharge) hbound D
  refine ⟨J, ?_⟩
  intro a b ha hab hb G M hM hcont hpoint hnorm hwork
  let μ := ownershipTimeMeasure a b
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let Q := physicalSourceFourierProjection D
  let Gp (t : ℝ) := Q (G t)
  let E (t : ℝ) := F t - Q (F t)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hsub : Icc a b ⊆ Icc 0 horizon := Icc_subset_Icc ha hb
  have hFcont : ContinuousOn F (Icc a b) := (hu.continuousOn_physicalPeriodicSource hhorizon).mono hsub
  have hGpcont : ContinuousOn Gp (Icc a b) := Q.continuous.comp_continuousOn hcont
  have hEcont : ContinuousOn E (Icc a b) := hFcont.sub (Q.continuous.comp_continuousOn hFcont)
  have hGa : ∀ᵐ t ∂μ, ‖G t‖ ≤ M := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc a b) from measurableSet_Ioc)] with t ht
    exact hpoint t (Ioc_subset_Icc_self ht)
  have hGpa : ∀ᵐ t ∂μ, ‖Gp t‖ ≤ M := hGa.mono fun t ht =>
    (norm_physicalSourceFourierProjection_le D (G t)).trans ht
  have hEa : ∀ᵐ t ∂μ, ‖E t‖ ≤ ε := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc a b) from measurableSet_Ioc)] with t ht
    exact (hD t (hsub (Ioc_subset_Icc_self ht))).le
  have hG : MemLp G 2 μ := MemLp.of_bound
    ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M hGa
  have hGp : MemLp Gp 2 μ := MemLp.of_bound
    ((hGpcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M hGpa
  have hE : MemLp E 2 μ := MemLp.of_bound
    ((hEcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ε hEa
  have hF := hu.memLp_physicalPeriodicSource ha (hb.trans_lt hhorizon)
  let g := hG.toLp G
  let gp := hGp.toLp Gp
  let f := hF.toLp F
  let e := hE.toLp E
  have hg : ‖g‖ ≤ bound := (norm_toLp_annularSource_le hab hM hG hGa).trans hnorm
  have hgp : ‖gp‖ ≤ bound := (norm_toLp_annularSource_le hab hM hGp hGpa).trans hnorm
  have he : ‖e‖ ≤ ε * root := by
    refine (norm_toLp_annularSource_le hab hε.le hE hEa).trans ?_
    apply mul_le_mul_of_nonneg_left _ hε.le
    exact Real.sqrt_le_sqrt ((sub_le_self b ha).trans (hb.trans (le_max_right _ _)))
  have hpair : ⟪gp, f⟫_ℂ = ⟪g, f - e⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hGp.coeFn_toLp, hG.coeFn_toLp, hF.coeFn_toLp, hE.coeFn_toLp,
      Lp.coeFn_sub f e] with t hgp' hg' hf' he' hsub'
    change ⟪gp t, f t⟫_ℂ = ⟪g t, (f - e) t⟫_ℂ
    rw [hgp', hg', hf', hsub']
    change ⟪Gp t, F t⟫_ℂ = ⟪G t, f t - e t⟫_ℂ
    rw [hf', he']
    have heq : F t - E t = Q (F t) := by dsimp only [E]; abel
    rw [heq]
    exact inner_physicalSourceFourierProjection D (G t) (F t)
  have hGI : Integrable (fun t => ⟪G t, F t⟫_ℂ) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) g f).congr ?_
    filter_upwards [hG.coeFn_toLp, hF.coeFn_toLp] with t hgt hft
    rw [show g t = G t from hgt, show f t = F t from hft]
  have hreal : (∫ t in Ioc a b, ⟪G t, F t⟫_ℂ).re =
      ∫ t in Ioc a b, (⟪G t, F t⟫_ℂ).re := (Complex.reCLM.integral_comp_comm hGI).symm
  have hforce : charge ≤ ‖⟪g, f⟫_ℂ‖ := by
    have hinner : ⟪g, f⟫_ℂ = ∫ t in Ioc a b, ⟪G t, F t⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hG.coeFn_toLp, hF.coeFn_toLp] with t hgt hft
      rw [show g t = G t from hgt, show f t = F t from hft]
    exact ((hwork.trans_eq (congrArg abs hreal.symm)).trans (Complex.abs_re_le_norm _)).trans_eq
      (congrArg norm hinner.symm)
  have hεbudget : bound * (ε * root) ≤ charge / 4 := by
    calc
      _ = ε * (bound * root) := by ring
      _ ≤ ε * (bound * root + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = charge / 4 := by dsimp only [ε]; field_simp <;> ring
  have herror : ‖⟪g, e⟫_ℂ‖ ≤ charge / 4 :=
    (norm_inner_le_norm _ _).trans ((mul_le_mul hg he (norm_nonneg _) hbound.le).trans hεbudget)
  have hforcep : charge / 2 ≤ ‖⟪gp, f⟫_ℂ‖ := by
    have htriangle : ‖⟪g, f⟫_ℂ‖ ≤ ‖⟪gp, f⟫_ℂ‖ + ‖⟪g, e⟫_ℂ‖ := by
      calc
        _ = ‖⟪gp, f⟫_ℂ + ⟪g, e⟫_ℂ‖ := by rw [hpair, inner_sub_right]; congr 1; ring
        _ ≤ _ := norm_add_le _ _
    linarith
  have hforcep' : charge / 2 ≤ ‖∫ t in Ioc a b, ⟪Gp t, F t⟫_ℂ‖ := by
    have heq : ⟪gp, f⟫_ℂ = ∫ t in Ioc a b, ⟪Gp t, F t⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hGp.coeFn_toLp, hF.coeFn_toLp] with t hgt hft
      rw [show gp t = Gp t from hgt, show f t = F t from hft]
    exact hforcep.trans_eq (congrArg norm heq)
  have hsupport : ∀ᵐ t ∂μ, ∀ i ∉ D, physicalPeriodicSourceBasis.repr (Gp t) i = 0 := by
    filter_upwards with t
    exact fun i hi => physicalSourceFourierProjection_repr_eq_zero_of_notMem D (G t) i hi
  obtain ⟨P, hP, hmass⟩ := hJ ha hab hb Gp hGp hgp hsupport (fun _ => True) (by simp) hforcep'
  refine ⟨P, fun j hj => (hP j hj).1, ?_⟩
  change (charge / (4 * bound)) ^ 2 ≤ ∑ j ∈ P,
    ‖∫ t in Ioc a b, ⟪ownershipInteractionPacketAtom (r := a) (s := b) j t, F t⟫_ℂ‖ ^ 2
  convert hmass using 1 <;> ring

end NavierStokes
