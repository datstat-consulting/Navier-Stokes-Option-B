import AffineCutoffEnergyBalance

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

/-- The product measure used for the full spatial gradient on a time strip. -/
noncomputable abbrev affineGradientStripMeasure (a b : ℝ) : Measure Spacetime :=
  (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc a b))

theorem affineGradientStripMeasure_eq_restrict (a b : ℝ) :
    affineGradientStripMeasure a b = ((volume : Measure Space).prod (volume : Measure ℝ)).restrict
      ((univ : Set Space) ×ˢ Ioc a b) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

theorem affineGradientStripMeasure_mono {a b c d : ℝ} (hleft : c ≤ a) (hright : b ≤ d) :
    affineGradientStripMeasure a b ≤ affineGradientStripMeasure c d := by
  rw [affineGradientStripMeasure_eq_restrict, affineGradientStripMeasure_eq_restrict]
  exact Measure.restrict_mono_set _ (Set.prod_mono Subset.rfl (Ioc_subset_Ioc hleft hright))

theorem affineCutoffCylinderMeasure_le_affineGradientStripMeasure (χ : Space → ℝ) (a b : ℝ) :
    affineCutoffCylinderMeasure χ a b ≤ affineGradientStripMeasure a b := by
  rw [affineGradientStripMeasure_eq_restrict, affineCutoffCylinderMeasure, Measure.prod_restrict]
  exact Measure.restrict_mono_set _ (Set.prod_mono (subset_univ _) Subset.rfl)

/-- Integrability on the integer backward strips restricts to every
    finite strip with terminal time at or below zero. -/
theorem memLp_affineSpatialGradient_of_ancient_strips {W : Velocity}
    (hgrad : ∀ k : ℕ, MemLp (fun z : Spacetime => spatialGradientTensor (spatialFDeriv W z)) 2
      (affineGradientStripMeasure (-(k : ℝ)) 0))
    {a b : ℝ} (hb : b ≤ 0) :
    MemLp (fun z : Spacetime => spatialGradientTensor (spatialFDeriv W z)) 2
      (affineGradientStripMeasure a b) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (-a)
  exact (hgrad k).mono_measure (affineGradientStripMeasure_mono (neg_le_of_neg_le hk) hb)

set_option maxHeartbeats 900000 in
/-- The physical spatial gradient on the strip supplies the cutoff
    gradient used in the energy balance. -/
theorem memLp_affineCutoffGradient_of_strip
    {χ : Space → ℝ} {W : Velocity} {a b : ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hgrad : MemLp (fun z : Spacetime => spatialGradientTensor (spatialFDeriv W z)) 2
      (affineGradientStripMeasure a b)) :
    MemLp (fun z : Spacetime => χ z.1 • spatialGradientTensor (spatialFDeriv W z)) 2
      (affineCutoffCylinderMeasure χ a b) := by
  let μ := affineCutoffCylinderMeasure χ a b
  let g (z : Spacetime) := spatialGradientTensor (spatialFDeriv W z)
  have hg : MemLp g 2 μ := hgrad.mono_measure (affineCutoffCylinderMeasure_le_affineGradientStripMeasure χ a b)
  obtain ⟨C, hC⟩ := hχc.exists_bound_of_continuousOn hχ.continuousOn
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hχBound (x : Space) : ‖χ x‖ ≤ M := by
    by_cases hx : x ∈ tsupport χ
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact hM
  refine (hg.const_smul M).of_le
    ((hχ.comp continuous_fst).aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun z => by
    change ‖χ z.1 • g z‖ ≤ ‖M • g z‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hχBound z.1) (norm_nonneg _)

/-- The cylinder L² representative of the weighted physical gradient. -/
noncomputable def affineCutoffGradientLp_of_strip
    {χ : Space → ℝ} {W : Velocity} {a b : ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hgrad : MemLp (fun z : Spacetime => spatialGradientTensor (spatialFDeriv W z)) 2
      (affineGradientStripMeasure a b)) :
    Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b) :=
  (memLp_affineCutoffGradient_of_strip hχ hχc hgrad).toLp _

theorem ae_affineCutoffGradientLp_of_strip_eq
    {χ : Space → ℝ} {W : Velocity} {a b : ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hgrad : MemLp (fun z : Spacetime => spatialGradientTensor (spatialFDeriv W z)) 2
      (affineGradientStripMeasure a b)) :
    (fun z => affineCutoffGradientLp_of_strip hχ hχc hgrad z) =ᵐ[affineCutoffCylinderMeasure χ a b]
      fun z => χ z.1 • spatialGradientTensor (spatialFDeriv W z) :=
  (memLp_affineCutoffGradient_of_strip hχ hχc hgrad).coeFn_toLp

theorem affineCutoffGradientLp_of_strip_eq_smooth
    {χ : Space → ℝ} {W : Velocity} {a b : ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hW : ContDiff ℝ ∞ W)
    (hgrad : MemLp (fun z : Spacetime => spatialGradientTensor (spatialFDeriv W z)) 2
      (affineGradientStripMeasure a b)) :
    affineCutoffGradientLp_of_strip hχ hχc hgrad = affineCutoffGradientLp hχ hχc hW a b :=
  Lp.ext ((ae_affineCutoffGradientLp_of_strip_eq hχ hχc hgrad).trans
    (ae_affineCutoffGradientLp_eq hχ hχc hW a b).symm)

set_option maxHeartbeats 1200000 in
/-- The metric dissipation integral uses the represented cutoff of the
    actual spatial gradient. -/
theorem affineCutoffDissipation_eq_integral_metricGradient_of_rep
    {χ : Space → ℝ} {W : Velocity} {F : ℝ → Space ≃L[ℝ] Space} {a b : ℝ} (hab : a ≤ b)
    {q : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hq : (fun z => q z) =ᵐ[affineCutoffCylinderMeasure χ a b]
      fun z => χ z.1 • spatialGradientTensor (spatialFDeriv W z))
    (hF : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b)) :
    let μ := affineCutoffCylinderMeasure χ a b
    let d (z : Spacetime) := ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (q z)‖ ^ 2
    Integrable d μ ∧
      (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) W (x, t)) = ∫ z, d z ∂μ := by
  intro μ d
  let T (t : ℝ) := affineGradientTensorOperator (F t).symm.toContinuousLinearMap
  let dphys (z : Spacetime) := χ z.1 ^ 2 * affineOneFormDissipation (F z.2) W z
  have hT : ContinuousOn T (Icc a b) := continuous_affineGradientTensorOperator.comp_continuousOn hF
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hT
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  have hμ : Measure.QuasiMeasurePreserving Prod.snd μ ν := Measure.quasiMeasurePreserving_snd
  have hMeas : AEStronglyMeasurable (fun z : Spacetime => T z.2) μ :=
    ((hT.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).comp_quasiMeasurePreserving hμ
  have hBound : ∀ᵐ z ∂μ, ‖T z.2‖ ≤ B := hμ.tendsto_ae.eventually
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hC t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _))
  let L := pointwiseL2Operator (fun z : Spacetime => T z.2) hMeas hB hBound
  have hL : (fun z => L q z) =ᵐ[μ] fun z => T z.2 (q z) :=
    coeFn_pointwiseL2Operator hMeas hB hBound q
  have hd : Integrable d μ := by
    have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (L q))).mp (Lp.memLp (L q))
    exact hsq.congr (hL.mono fun _ hz => congrArg (fun A : SpatialGradientTensor => ‖A‖ ^ 2) hz)
  have heq : dphys =ᵐ[μ] d := by
    filter_upwards [hq] with z hz
    change dphys z = ‖T z.2 (q z)‖ ^ 2
    rw [show q z = _ from hz]
    simp only [dphys, T, affineOneFormDissipation_eq_norm_affineGradientTensor, map_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨hd, ?_⟩
  change (∫ t in a..b, ∫ x, dphys (x, t)) = ∫ z, d z ∂μ
  calc
    _ = ∫ t in Ioc a b, ∫ x in tsupport χ, dphys (x, t) := by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ =>
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [dphys, image_eq_zero_of_notMem_tsupport (show x ∉ tsupport χ from hx)]).symm
    _ = ∫ z, dphys z ∂μ := (integral_prod_symm _ (hd.congr heq.symm)).symm
    _ = _ := integral_congr_ae heq

/-- The full strip L² gradient supplies the metric dissipation density
    for the cutoff energy identity. -/
theorem affineCutoffDissipation_eq_integral_metricGradient_of_strip
    {χ : Space → ℝ} {W : Velocity} {F : ℝ → Space ≃L[ℝ] Space} {a b : ℝ} (hab : a ≤ b)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hgrad : MemLp (fun z : Spacetime => spatialGradientTensor (spatialFDeriv W z)) 2
      (affineGradientStripMeasure a b))
    (hF : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b)) :
    let μ := affineCutoffCylinderMeasure χ a b
    let q := affineCutoffGradientLp_of_strip hχ hχc hgrad
    let d (z : Spacetime) := ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (q z)‖ ^ 2
    Integrable d μ ∧
      (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) W (x, t)) = ∫ z, d z ∂μ :=
  affineCutoffDissipation_eq_integral_metricGradient_of_rep hab
    (ae_affineCutoffGradientLp_of_strip_eq hχ hχc hgrad) hF

end NavierStokes
