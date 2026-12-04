import AnnularKernel
import PhaseSpaceCompactness
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Fourier tails of spatial cutoffs

The Fourier transform of a scaled spatial cutoff convolves the original
spectrum. A positive separation from the input band lets Schur's estimate
control the weighted output outside the enlarged annulus.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

/-- The profile `χ (x / R)` as a Schwartz map. -/
noncomputable def dilatedSpatialCutoff (χ : 𝓢(V, ℂ)) (R : ℝ) (hR : R ≠ 0) : 𝓢(V, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((Units.mk0 R hR)⁻¹ • ContinuousLinearEquiv.refl ℝ V) χ

theorem dilatedSpatialCutoff_apply (χ : 𝓢(V, ℂ)) (R : ℝ) (hR : R ≠ 0) (x : V) :
    dilatedSpatialCutoff χ R hR x = χ (R⁻¹ • x) := by
  simp only [dilatedSpatialCutoff, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, ContinuousLinearEquiv.smul_apply, ContinuousLinearEquiv.refl_apply]
  rfl

/-- The exact Fourier scaling for a spatial cutoff on the affine chart. -/
theorem fourier_dilatedSpatialCutoff (χ : 𝓢(V, ℂ)) {R : ℝ} (hR : 0 < R) (ξ : V) :
    (𝓕 (dilatedSpatialCutoff χ R hR.ne') : 𝓢(V, ℂ)) ξ =
      ((R ^ Module.finrank ℝ V : ℝ) : ℂ) * (𝓕 χ : 𝓢(V, ℂ)) (R • ξ) := by
  let J (x : V) := 𝐞 (-⟪x, ξ⟫_ℝ) • dilatedSpatialCutoff χ R hR.ne' x
  let D := R ^ Module.finrank ℝ V
  have hD : 0 < D := pow_pos hR _
  have hh := (volume : Measure V).integral_comp_smul_of_nonneg J R (hR := hR.le)
  have hphase (x : V) : J (R • x) = 𝐞 (-⟪x, R • ξ⟫_ℝ) • χ x := by
    simp [J, dilatedSpatialCutoff_apply, real_inner_smul_left, real_inner_smul_right, smul_smul, hR.ne']
  simp only [hphase] at hh
  have hscale := congrArg (fun z : ℂ => D • z) hh
  change D • (∫ x : V, 𝐞 (-⟪x, R • ξ⟫_ℝ) • χ x) = D • (D⁻¹ • ∫ x, J x) at hscale
  have hcanc (z : ℂ) : D • (D⁻¹ • z) = z := by
    simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hD.ne',
      Complex.ofReal_one, one_mul]
  rw [hcanc] at hscale
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  exact hscale.symm

/-- The first absolute Fourier moment scales inversely with the cutoff radius. -/
theorem integral_fourier_dilatedSpatialCutoff_first_moment (χ : 𝓢(V, ℂ))
    {R : ℝ} (hR : 0 < R) :
    (∫ ξ : V, ‖ξ‖ * ‖(𝓕 (dilatedSpatialCutoff χ R hR.ne') : 𝓢(V, ℂ)) ξ‖) =
      R⁻¹ * ∫ ξ : V, ‖ξ‖ * ‖(𝓕 χ : 𝓢(V, ℂ)) ξ‖ := by
  let D := R ^ Module.finrank ℝ V
  let φ := (𝓕 χ : 𝓢(V, ℂ))
  let f (ξ : V) := ‖ξ‖ * ‖φ ξ‖
  have hD : 0 < D := pow_pos hR _
  have hpoint (ξ : V) : ‖ξ‖ * ‖(𝓕 (dilatedSpatialCutoff χ R hR.ne') : 𝓢(V, ℂ)) ξ‖ =
      (R⁻¹ * D) * f (R • ξ) := by
    rw [fourier_dilatedSpatialCutoff χ hR, norm_mul, Complex.norm_of_nonneg hD.le]
    simp only [f, norm_smul, Real.norm_of_nonneg hR.le]
    field_simp [hR.ne']
    rfl
  simp only [hpoint, integral_const_mul]
  rw [(volume : Measure V).integral_comp_smul_of_nonneg f R (hR := hR.le)]
  change R⁻¹ * D * (D⁻¹ * _) = R⁻¹ * _
  rw [mul_assoc, ← mul_assoc D, mul_inv_cancel₀ hD.ne', one_mul]

section CutoffFourier

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem memLp_schwartzCutoff (χ : 𝓢(V, ℂ)) (u : L² F) :
    MemLp (fun x => χ x • u x) 2 (volume : Measure V) := by
  let C := SchwartzMap.seminorm ℂ 0 0 χ
  have hC : 0 ≤ C := apply_nonneg _ _
  apply ((Lp.memLp u).const_smul (C : ℂ)).of_le
    (χ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
  refine Eventually.of_forall fun x => ?_
  rw [Pi.smul_apply, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ χ x) (norm_nonneg _)

/-- Pointwise multiplication by the spatial cutoff on the `L²` velocity. -/
noncomputable def schwartzCutoffL2 (χ : 𝓢(V, ℂ)) (u : L² F) : L² F :=
  (memLp_schwartzCutoff χ u).toLp (fun x => χ x • u x)

omit [CompleteSpace F] in
theorem coeFn_schwartzCutoffL2 (χ : 𝓢(V, ℂ)) (u : L² F) :
    (fun x => schwartzCutoffL2 χ u x) =ᵐ[volume] fun x => χ x • u x :=
  (memLp_schwartzCutoff χ u).coeFn_toLp

omit [CompleteSpace F] in
theorem norm_schwartzCutoffL2_le (χ : 𝓢(V, ℂ)) (u : L² F) :
    ‖schwartzCutoffL2 χ u‖ ≤ SchwartzMap.seminorm ℂ 0 0 χ * ‖u‖ := by
  let C := SchwartzMap.seminorm ℂ 0 0 χ
  have hC : 0 ≤ C := apply_nonneg _ _
  have h := eLpNorm_mono_ae (p := (2 : ℝ≥0∞))
    (show ∀ᵐ x ∂(volume : Measure V), ‖χ x • u x‖ ≤ ‖((C : ℂ) • (u : V → F)) x‖ from
      Eventually.of_forall fun x => by
        rw [Pi.smul_apply, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ χ x) (norm_nonneg _))
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC] at h
  have hfin : ENNReal.ofReal C * eLpNorm (u : V → F) 2 (volume : Measure V) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top u).ne
  change ‖(memLp_schwartzCutoff χ u).toLp (fun x => χ x • u x)‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono hfin h

/-- Spatial multiplication by a Schwartz cutoff as a bounded complex
    linear map on the physical `L²` fields. -/
noncomputable def schwartzCutoffL2CLM (χ : 𝓢(V, ℂ)) : L² F →L[ℂ] L² F := by
  let L : L² F →ₗ[ℂ] L² F :=
    { toFun := schwartzCutoffL2 χ
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [coeFn_schwartzCutoffL2 χ (u + v), coeFn_schwartzCutoffL2 χ u,
          coeFn_schwartzCutoffL2 χ v, Lp.coeFn_add u v,
          Lp.coeFn_add (schwartzCutoffL2 χ u) (schwartzCutoffL2 χ v)]
          with x huv hu hv hsum hcut
        change (u + v) x = u x + v x at hsum
        change (schwartzCutoffL2 χ u + schwartzCutoffL2 χ v) x =
          schwartzCutoffL2 χ u x + schwartzCutoffL2 χ v x at hcut
        rw [huv, hcut, hu, hv, hsum, smul_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [coeFn_schwartzCutoffL2 χ (c • u), coeFn_schwartzCutoffL2 χ u,
          Lp.coeFn_smul c u, Lp.coeFn_smul c (schwartzCutoffL2 χ u)] with x hcu hu hsmul hcut
        change schwartzCutoffL2 χ (c • u) x = (c • schwartzCutoffL2 χ u) x
        change (c • u) x = c • u x at hsmul
        change (c • schwartzCutoffL2 χ u) x = c • schwartzCutoffL2 χ u x at hcut
        rw [hcu, hcut, hu, hsmul, smul_comm] }
  exact L.mkContinuous (SchwartzMap.seminorm ℂ 0 0 χ) (norm_schwartzCutoffL2_le χ)

omit [CompleteSpace F] in
@[simp]
theorem schwartzCutoffL2CLM_apply (χ : 𝓢(V, ℂ)) (u : L² F) :
    schwartzCutoffL2CLM χ u = schwartzCutoffL2 χ u := rfl

omit [CompleteSpace F] in
theorem norm_dilatedSpatialCutoffL2_le (χ : 𝓢(V, ℂ)) (R : ℝ) (hR : R ≠ 0) (u : L² F) :
    ‖schwartzCutoffL2 (dilatedSpatialCutoff χ R hR) u‖ ≤ SchwartzMap.seminorm ℂ 0 0 χ * ‖u‖ := by
  let C := SchwartzMap.seminorm ℂ 0 0 χ
  have hC : 0 ≤ C := apply_nonneg _ _
  have h := eLpNorm_mono_ae (p := (2 : ℝ≥0∞))
    (show ∀ᵐ x ∂(volume : Measure V), ‖dilatedSpatialCutoff χ R hR x • u x‖ ≤ ‖((C : ℂ) • (u : V → F)) x‖ from
      Eventually.of_forall fun x => by
        rw [Pi.smul_apply, dilatedSpatialCutoff_apply, norm_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ χ _) (norm_nonneg _))
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC] at h
  have hfin : ENNReal.ofReal C * eLpNorm (u : V → F) 2 (volume : Measure V) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top u).ne
  change ‖(memLp_schwartzCutoff (dilatedSpatialCutoff χ R hR) u).toLp
    (fun x => dilatedSpatialCutoff χ R hR x • u x)‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono hfin h

private theorem fourier_cutoff_inverseFourier (χ : 𝓢(V, ℂ)) (v : V → F)
    (hv : Integrable v) (ξ : V) :
    𝓕 (fun x => χ x • (𝓕⁻ v) x) ξ = ∫ η, (𝓕 χ : 𝓢(V, ℂ)) (ξ - η) • v η := by
  let p (x : V) := (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) * χ x
  have hp : Integrable p := by
    refine (χ.integrable (μ := (volume : Measure V))).norm.mono' ?_ ?_
    · have hinner : Continuous (fun x : V => ⟪x, ξ⟫_ℝ) := continuous_id.inner continuous_const
      have hc : Continuous p := ((continuous_subtype_val.comp Real.continuous_fourierChar).comp
        hinner.neg).mul χ.continuous
      exact hc.aestronglyMeasurable
    · exact Eventually.of_forall fun x => by simp only [p, norm_mul, Circle.norm_coe, one_mul, le_rfl]
  have hpFourier (η : V) : (𝓕⁻ p) η = (𝓕 χ : 𝓢(V, ℂ)) (ξ - η) := by
    rw [Real.fourierInv_eq, SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hphase : ⟪x, η⟫_ℝ + -⟪x, ξ⟫_ℝ = -⟪x, ξ - η⟫_ℝ := by
      rw [inner_sub_right]
      ring
    change 𝐞 ⟪x, η⟫_ℝ • p x = 𝐞 (-⟪x, ξ - η⟫_ℝ) • χ x
    rw [← hphase, AddChar.map_add_eq_mul]
    simp only [p, Circle.smul_def, Circle.coe_mul, smul_eq_mul, mul_assoc]
  calc
    _ = ∫ x, p x • (𝓕⁻ v) x := by simp only [Real.fourier_eq, p, ← smul_smul, Circle.smul_def]
    _ = ∫ η, (𝓕⁻ p) η • v η := integral_inverseFourier_smul_swap hv hp
    _ = _ := integral_congr_ae (Eventually.of_forall fun η => congrArg (fun a : ℂ => a • v η) (hpFourier η))

/-- Multiplying a band-limited `L²` field by a Schwartz cutoff produces
    the convolution of the cutoff transform with the input spectrum. -/
theorem ae_fourier_schwartzCutoffL2_fourierInv (χ : 𝓢(V, ℂ)) (v : L² F)
    (hv : Integrable (v : V → F)) :
    (fun ξ => (𝓕 (schwartzCutoffL2 χ (𝓕⁻ v))) ξ) =ᵐ[volume]
      fun ξ => ∫ η, (𝓕 χ : 𝓢(V, ℂ)) (ξ - η) • v η := by
  let u := schwartzCutoffL2 χ (𝓕⁻ v)
  let g (x : V) := χ x • (𝓕⁻ (v : V → F)) x
  have heq : (u : V → F) =ᵐ[volume] g :=
    (coeFn_schwartzCutoffL2 χ (𝓕⁻ v)).trans
      ((ae_inverseFourierLp_eq_integral_of_integrable v hv).mono fun x hx => congrArg (χ x • ·) hx)
  let M : ℝ := ∫ η, ‖v η‖
  have hnorm (x : V) : ‖(𝓕⁻ (v : V → F)) x‖ ≤ M := by
    rw [Real.fourierInv_eq]
    simpa only [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, M] using
      (norm_integral_le_integral_norm (fun η : V => 𝐞 ⟪η, x⟫_ℝ • v η))
  have hg : Integrable g := by
    refine ((χ.integrable (μ := (volume : Measure V))).norm.mul_const M).mono'
      ((Lp.aestronglyMeasurable u).congr heq) (Eventually.of_forall fun x => ?_)
    rw [show g x = χ x • (𝓕⁻ (v : V → F)) x from rfl, norm_smul]
    exact mul_le_mul_of_nonneg_left (hnorm x) (norm_nonneg _)
  filter_upwards [ae_fourierLp_eq_integral_of_integrable u (hg.congr heq.symm)] with ξ hξ
  calc
    (𝓕 u) ξ = 𝓕 (u : V → F) ξ := hξ
    _ = 𝓕 g ξ := by
      rw [Real.fourier_eq, Real.fourier_eq]
      exact integral_congr_ae (heq.mono fun x hx => congrArg (𝐞 (-⟪x, ξ⟫_ℝ) • ·) hx)
    _ = _ := fourier_cutoff_inverseFourier χ v hv ξ

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
theorem integrable_of_compact_spectrum {K : Set V} (hK : IsCompact K) (v : L² F)
    (hsupp : ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → v ξ = 0) :
    Integrable (v : V → F) := by
  have hvK := ((Lp.memLp v).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
  refine ((integrable_indicator_iff hK.isClosed.measurableSet).mpr hvK).congr ?_
  filter_upwards [hsupp] with ξ hξ
  by_cases h : ξ ∈ K
  · simp [h]
  · simp [h, hξ h]

omit [CompleteSpace F] in
private theorem schwartzCutoffL2_cutoffL2_of_eq_zero
    {S : Set V} (hS : MeasurableSet S) (χ : 𝓢(V, ℂ)) (hχ : ∀ x ∉ S, χ x = 0)
    (f : L² F) :
    schwartzCutoffL2 χ (cutoffL2 hS f) = schwartzCutoffL2 χ f := by
  apply Lp.ext
  filter_upwards [coeFn_schwartzCutoffL2 χ (cutoffL2 hS f),
    coeFn_schwartzCutoffL2 χ f, ae_cutoffL2_eq hS f] with x hcut hfull hsp
  rw [hcut, hfull, hsp]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
  · simp only [hχ x hx, zero_smul]

set_option maxHeartbeats 260000 in
set_option maxRecDepth 1800 in
/-- Bounded input in a compact Fourier band gives compact physical
    snapshots after applying a compactly supported Schwartz cutoff. -/
theorem exists_compact_schwartzCutoffL2_of_band [ProperSpace F]
    {K S : Set V} (hK : IsCompact K) (hS : IsCompact S)
    (χ : 𝓢(V, ℂ)) (hχ : ∀ x ∉ S, χ x = 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : Set (L² F), IsCompact C ∧
      ∀ (v : L² F), ‖v‖ ≤ M → (∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → v ξ = 0) →
        schwartzCutoffL2 χ (𝓕⁻ v) ∈ C := by
  let V₀ := {v : L² F // ‖v‖ ≤ M}
  let P (v : V₀) := cutoffL2 hS.isClosed.measurableSet
    (𝓕⁻ (cutoffL2 hK.isClosed.measurableSet v.val))
  have hP : IsCompact (closure (range P)) :=
    isCompact_closure_spatialFourierCutoff hS hK (fun v : V₀ => v.val) hM (fun v => v.property)
  have hL : Continuous (schwartzCutoffL2 (F := F) χ) := (schwartzCutoffL2CLM χ).continuous
  refine ⟨schwartzCutoffL2 χ '' closure (range P), hP.image hL, ?_⟩
  intro v hv hsupp
  have hf : cutoffL2 hK.isClosed.measurableSet v = v :=
    cutoffL2_eq_self_of_support hK.isClosed.measurableSet v hsupp
  have he : P ⟨v, hv⟩ = cutoffL2 hS.isClosed.measurableSet (𝓕⁻ v) :=
    congrArg (fun s : L² F => cutoffL2 hS.isClosed.measurableSet (𝓕⁻ s)) hf
  have hmem : P ⟨v, hv⟩ ∈ closure (range P) :=
    subset_closure (show P ⟨v, hv⟩ ∈ range P from ⟨⟨v, hv⟩, rfl⟩)
  rw [← schwartzCutoffL2_cutoffL2_of_eq_zero hS.isClosed.measurableSet χ hχ (𝓕⁻ v), ← he]
  exact ⟨P ⟨v, hv⟩, hmem, rfl⟩

/-- The compact snapshot conclusion holds at any positive dilated radius. -/
theorem exists_compact_dilatedSpatialCutoffL2_of_band [ProperSpace F]
    {K S : Set V} (hK : IsCompact K) (hS : IsCompact S)
    (χ : 𝓢(V, ℂ)) (hχ : ∀ x ∉ S, χ x = 0) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : Set (L² F), IsCompact C ∧
      ∀ (v : L² F), ‖v‖ ≤ M → (∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → v ξ = 0) →
        schwartzCutoffL2 (dilatedSpatialCutoff χ R hR.ne') (𝓕⁻ v) ∈ C := by
  let S' := (fun x : V => R • x) '' S
  have hS' : IsCompact S' := hS.image (continuous_const.smul continuous_id)
  refine exists_compact_schwartzCutoffL2_of_band hK hS' _ (fun x hx => ?_) hM
  rw [dilatedSpatialCutoff_apply]
  apply hχ
  intro hin
  exact hx ⟨R⁻¹ • x, hin, by
    change R • (R⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩

end CutoffFourier

/-- The inhomogeneous Bessel weight for the Fourier realization of `H^s`. -/
noncomputable def annularSobolevWeight (s : ℝ) (ξ : V) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (s / 2)

theorem continuous_annularSobolevWeight (s : ℝ) : Continuous (annularSobolevWeight s) := by
  unfold annularSobolevWeight
  have h : Continuous (fun ξ : V => (1 : ℝ) + ‖ξ‖ ^ 2) := continuous_const.add (continuous_norm.pow 2)
  exact h.rpow_const fun ξ => Or.inl ((by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')

theorem annularSobolevWeight_le_pow (s : ℝ) :
    ∃ m : ℕ, ∀ ξ : V, annularSobolevWeight s ξ ≤ (1 + ‖ξ‖) ^ m := by
  obtain ⟨m, hm⟩ := exists_nat_gt s
  refine ⟨m, fun ξ => ?_⟩
  have hx : 0 ≤ ‖ξ‖ := norm_nonneg _
  have hbase : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ ≤ (1 + ‖ξ‖ ^ 2) ^ ((m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hbase (div_le_div_of_nonneg_right hm.le (by norm_num))
    _ = (Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ m := by
      rw [← Real.rpow_natCast (Real.sqrt (1 + ‖ξ‖ ^ 2)) m, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((Real.sqrt_le_left (by positivity)).mpr (by nlinarith)) _

theorem cutoff_weight_displacement_le (m : ℕ) {M : ℝ} (hM : 0 ≤ M)
    {x y : V} (hy : ‖y‖ ≤ M) :
    (1 + ‖x‖) ^ m ≤ (1 + M) ^ m * 2 ^ m * (1 + ‖x - y‖ ^ m) := by
  let d := ‖x - y‖
  have hd : 0 ≤ d := norm_nonneg _
  have htri : ‖x‖ ≤ d + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hab : 1 + ‖x‖ ≤ (1 + M) * (1 + d) := by
    nlinarith [mul_nonneg hM hd]
  have hpow : (1 + d) ^ m ≤ 2 ^ m * (1 + d ^ m) := by
    by_cases h : d ≤ 1
    · refine (pow_le_pow_left₀ (by positivity) (show 1 + d ≤ (2 : ℝ) by linarith) m).trans ?_
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg hd _))
    · have h' : 1 + d ≤ 2 * d := by linarith
      refine (pow_le_pow_left₀ (by positivity) h' m).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  calc
    _ ≤ ((1 + M) * (1 + d)) ^ m := pow_le_pow_left₀ (by positivity) hab m
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem eLpNorm_two_cutoff_eq {G : Type*} [NormedAddCommGroup G] (g : V → G) :
    eLpNorm g 2 (volume : Measure V) = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by finiteness)]
  have h : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  have hmass : (∫⁻ x, ‖g x‖ₑ ^ ((2 : ℕ) : ℝ)) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) :=
    lintegral_congr_ae (Eventually.of_forall fun x => ENNReal.rpow_natCast ‖g x‖ₑ 2)
  rw [h, hmass]
  rfl

/-- An outer multiplier that equals one on an open neighborhood of the
    compact band has the positive separation needed in the Schur estimate. -/
theorem exists_annularCutoff_fourier_gap {K U : Set V} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {p : V → ℂ} (hp : EqOn p (fun _ => 1) U) :
    ∃ δ > (0 : ℝ), ∀ ξ η, η ∈ K → 1 - p ξ ≠ 0 → δ ≤ ‖ξ - η‖ := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ, hδ, fun ξ η hη hne => ?_⟩
  by_contra! hlt
  have hξ : ξ ∈ Metric.thickening δ K := Metric.mem_thickening_iff.mpr
    ⟨η, hη, by simpa only [dist_eq_norm, norm_sub_rev] using hlt⟩
  exact hne (sub_eq_zero.mpr (hp (hsub hξ)).symm)

/-- The spatial cutoff creates a rapidly decaying Fourier tail in every
    Sobolev order. The input is an arbitrary `L²` spectrum in the compact
    band. The outer multiplier is one within a positive distance of that
    band. -/
theorem annularCutoff_fourier_tail {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    {K : Set V} (hK : IsCompact K) (χ : 𝓢(V, ℂ)) {p : V → ℂ} (hp : Continuous p)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (houter : ∀ ξ, ‖1 - p ξ‖ ≤ B)
    (hgap : ∀ ξ η, η ∈ K → 1 - p ξ ≠ 0 → δ ≤ ‖ξ - η‖) (N : ℕ) (s : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (R : ℝ) (hR : 1 ≤ R) (v : L² F),
      (∀ᵐ η ∂(volume : Measure V), η ∉ K → v η = 0) →
      let u := schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne') (𝓕⁻ v)
      let g (ξ : V) := (((annularSobolevWeight s ξ : ℝ) : ℂ) * (1 - p ξ)) • (𝓕 u) ξ
      MemLp g 2 (volume : Measure V) ∧
        (eLpNorm g 2 (volume : Measure V)).toReal ≤ C * R⁻¹ ^ N * ‖v‖ := by
  classical
  obtain ⟨m, hm⟩ := annularSobolevWeight_le_pow s
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_id : Continuous (id : V → V)).continuousOn
  let A := B * ((1 + max M 0) ^ m * 2 ^ m)
  let φ : 𝓢(V, ℂ) := 𝓕 χ
  let J : ℝ := ∫ z : V, ‖z‖ ^ N * (1 + ‖z‖ ^ m) * ‖φ z‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hJ : 0 ≤ J := integral_nonneg fun z => by positivity
  refine ⟨A * δ⁻¹ ^ N * J, by positivity, fun R hR v hsupp => ?_⟩
  have hRp := zero_lt_one.trans_le hR
  let ψ := dilatedSpatialCutoff χ R hRp.ne'
  let u := schwartzCutoffL2 ψ (𝓕⁻ v)
  let c (ξ : V) := ((annularSobolevWeight s ξ : ℝ) : ℂ) * (1 - p ξ)
  let g (ξ : V) := c ξ • (𝓕 u) ξ
  let a (ξ η : V) := if η ∈ K then c ξ else 0
  have haGap (ξ η : V) (hne : a ξ η ≠ 0) : δ ≤ ‖ξ - η‖ := by
    have hη : η ∈ K := by
      by_contra h
      exact hne (by simp [a, h])
    refine hgap ξ η hη fun hz => hne ?_
    simp [a, hη, c, hz]
  have haWeight (ξ η : V) : ‖a ξ η‖ ≤ A * (1 + ‖ξ - η‖ ^ m) := by
    by_cases hη : η ∈ K
    · rw [show a ξ η = c ξ from if_pos hη]
      have hηM : ‖η‖ ≤ max M 0 := (hM η hη).trans (le_max_left _ _)
      have hw : 0 ≤ annularSobolevWeight s ξ := by dsimp [annularSobolevWeight]; positivity
      calc
        _ ≤ B * annularSobolevWeight s ξ := by
          simpa only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, mul_comm] using
            (mul_le_mul_of_nonneg_right (houter ξ) hw)
        _ ≤ _ := by
          dsimp [A]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((hm ξ).trans
            (cutoff_weight_displacement_le m (le_max_right M 0) hηM)) hB
    · simpa only [a, if_neg hη, norm_zero] using
        (mul_nonneg hA (by positivity : 0 ≤ 1 + ‖ξ - η‖ ^ m))
  let v₀ := (Lp.aestronglyMeasurable v).mk (v : V → F)
  have hv₀ : Measurable v₀ := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have hvrep : (v : V → F) =ᵐ[volume] v₀ := (Lp.aestronglyMeasurable v).ae_eq_mk
  let T (ξ : V) : F := ∫ η, ((R ^ Module.finrank ℝ V : ℝ) : ℂ) •
    ((a ξ η * φ (R • (ξ - η))) • v₀ η)
  have hcoupling : g =ᵐ[volume] T := by
    filter_upwards [ae_fourier_schwartzCutoffL2_fourierInv ψ v
      (integrable_of_compact_spectrum hK v hsupp)] with ξ hξ
    change c ξ • (𝓕 u) ξ = T ξ
    rw [hξ, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hvrep, hsupp] with η hrep hη
    rw [← hrep]
    by_cases hi : η ∈ K
    · rw [show a ξ η = c ξ from if_pos hi, fourier_dilatedSpatialCutoff χ hRp]
      simp only [smul_smul, ← mul_assoc, φ]
      rw [mul_comm (c ξ)]
    · simp [a, if_neg hi, hη hi]
  have hSchur := separated_annular_smul_kernel_tail (volume : Measure V) φ
    hA hδ hR N m haGap haWeight hv₀
  let D := A * (R * δ)⁻¹ ^ N * J
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have henergy : (∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal D ^ (2 : ℕ) * ∫⁻ η, ‖v η‖ₑ ^ (2 : ℕ) := by
    calc
      _ = ∫⁻ ξ, ‖T ξ‖ₑ ^ (2 : ℕ) :=
        lintegral_congr_ae (hcoupling.mono fun _ h => congrArg (fun w : F => ‖w‖ₑ ^ (2 : ℕ)) h)
      _ ≤ ENNReal.ofReal D ^ (2 : ℕ) * ∫⁻ η, ‖v₀ η‖ₑ ^ (2 : ℕ) := hSchur
      _ = _ := by
        congr 1
        exact lintegral_congr_ae
          (hvrep.symm.mono fun _ h => congrArg (fun w : F => ‖w‖ₑ ^ (2 : ℕ)) h)
  have hc : Continuous c := (Complex.continuous_ofReal.comp (continuous_annularSobolevWeight s)).mul
    (continuous_const.sub hp)
  have hg : AEStronglyMeasurable g volume := hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 u))
  have hpow (z : ℝ≥0∞) : (z ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = z := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hnorm : eLpNorm g 2 (volume : Measure V) ≤ ENNReal.ofReal D * ‖v‖ₑ := by
    rw [eLpNorm_two_cutoff_eq]
    refine (ENNReal.rpow_le_rpow henergy (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hpow, ← eLpNorm_two_cutoff_eq, ← Lp.enorm_def]
  have hfin : ENNReal.ofReal D * ‖v‖ₑ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top
  refine ⟨⟨hg, hnorm.trans_lt (lt_top_iff_ne_top.mpr hfin)⟩, ?_⟩
  have hr := ENNReal.toReal_mono hfin hnorm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD, toReal_enorm] at hr
  have hfactor : D = (A * δ⁻¹ ^ N * J) * R⁻¹ ^ N := by
    dsimp [D]
    rw [mul_inv_rev, mul_pow]
    ring
  rwa [hfactor] at hr

/-- The inner Fourier projection is a bounded multiplier supported in the
    compact input band. The weighted tail is controlled by the original
    velocity's `L²` norm. -/
theorem annularCutoff_projected_fourier_tail {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    {K : Set V} (hK : IsCompact K) (χ q : 𝓢(V, ℂ))
    (hq : ∀ η ∉ K, q η = 0) {p : V → ℂ} (hp : Continuous p)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (houter : ∀ ξ, ‖1 - p ξ‖ ≤ B)
    (hgap : ∀ ξ η, η ∈ K → 1 - p ξ ≠ 0 → δ ≤ ‖ξ - η‖) (N : ℕ) (s : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (R : ℝ) (hR : 1 ≤ R) (f : L² F),
      let v := schwartzCutoffL2 q (𝓕 f)
      let u := schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne') (𝓕⁻ v)
      let g (ξ : V) := (((annularSobolevWeight s ξ : ℝ) : ℂ) * (1 - p ξ)) • (𝓕 u) ξ
      MemLp g 2 (volume : Measure V) ∧
        (eLpNorm g 2 (volume : Measure V)).toReal ≤ C * R⁻¹ ^ N * ‖f‖ := by
  obtain ⟨C, hC, htail⟩ := annularCutoff_fourier_tail (F := F) hK χ hp hB hδ houter hgap N s
  let Q := SchwartzMap.seminorm ℂ 0 0 q
  have hQ : 0 ≤ Q := apply_nonneg _ _
  refine ⟨C * Q, mul_nonneg hC hQ, fun R hR f => ?_⟩
  let v := schwartzCutoffL2 q (𝓕 f)
  have hsupp : ∀ᵐ η ∂(volume : Measure V), η ∉ K → v η = 0 := by
    filter_upwards [coeFn_schwartzCutoffL2 q (𝓕 f)] with η hη hnot
    change (schwartzCutoffL2 q (𝓕 f)) η = 0
    rw [hη, hq η hnot, zero_smul]
  have hv : ‖v‖ ≤ Q * ‖f‖ := by
    simpa only [Lp.norm_fourier_eq] using norm_schwartzCutoffL2_le q (𝓕 f)
  have h := htail R hR v hsupp
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    C * R⁻¹ ^ N * ‖v‖ ≤ C * R⁻¹ ^ N * (Q * ‖f‖) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = C * Q * R⁻¹ ^ N * ‖f‖ := by ring

end NavierStokes
