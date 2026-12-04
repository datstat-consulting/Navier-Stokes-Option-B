import AffineMetricLp
import PhaseSpaceCompactness
import ShortTimeFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniform slab mass and affine escape

A compact family of nonzero snapshots has a common positive exterior slab
mass in every unit direction. This mass gives a quantitative tail test for
volume-preserving pullbacks.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

section SlabMass

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "L²" => Lp F 2 (volume : Measure V)

def slabExterior (e : V) (r : ℝ) : Set V := {x | r < |⟪e, x⟫_ℝ|}

theorem measurableSet_slabExterior (e : V) (r : ℝ) : MeasurableSet (slabExterior e r) :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_id).abs).measurableSet

private noncomputable def slabWeight (e x : V) : ℝ := min 1 |⟪e, x⟫_ℝ|

private theorem slabWeight_nonneg (e x : V) : 0 ≤ slabWeight e x :=
  le_min zero_le_one (abs_nonneg _)

private theorem slabWeight_le_one (e x : V) : slabWeight e x ≤ 1 := min_le_left _ _

private theorem continuous_slabWeight (e : V) : Continuous (slabWeight e) :=
  continuous_const.min (continuous_const.inner continuous_id).abs

private theorem continuous_slabWeight_direction (x : V) : Continuous (fun e => slabWeight e x) :=
  continuous_const.min (continuous_id.inner continuous_const).abs

private noncomputable def slabMultiplier (e : V) : L² →L[ℝ] L² :=
  pointwiseL2Operator (fun x => Real.sqrt (slabWeight e x) • ContinuousLinearMap.id ℝ F)
    ((Real.continuous_sqrt.comp (continuous_slabWeight e)).smul continuous_const).aestronglyMeasurable
    zero_le_one (Eventually.of_forall fun x => by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ ≤ Real.sqrt (slabWeight e x) * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.sqrt_nonneg _)
        _ ≤ 1 := by simpa only [mul_one, Real.sqrt_one] using Real.sqrt_le_sqrt (slabWeight_le_one e x))

private theorem ae_slabMultiplier_eq (e : V) (f : L²) :
    (fun x => slabMultiplier e f x) =ᵐ[volume] fun x => Real.sqrt (slabWeight e x) • f x := by
  unfold slabMultiplier
  exact coeFn_pointwiseL2Operator _ _ _ _

private theorem norm_sq_slabMultiplier (e : V) (f : L²) :
    ‖slabMultiplier e f‖ ^ 2 = ∫ x, slabWeight e x * ‖f x‖ ^ 2 := by
  rw [← integral_sq_norm_lp_eq]
  apply integral_congr_ae
  filter_upwards [ae_slabMultiplier_eq e f] with x hx
  rw [hx, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (slabWeight_nonneg _ _)]

omit [NormedSpace ℝ F] in
private theorem integrable_slabWeight_mul_sq (e : V) (f : L²) :
    Integrable (fun x => slabWeight e x * ‖f x‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  refine hi.mono' ((continuous_slabWeight e).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (slabWeight_nonneg _ _) (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (slabWeight_le_one _ _)

private theorem norm_slabMultiplier_apply_le (e : V) (f : L²) : ‖slabMultiplier e f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_sq_slabMultiplier, ← integral_sq_norm_lp_eq f]
  refine integral_mono (integrable_slabWeight_mul_sq e f)
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)) fun x => ?_
  exact mul_le_of_le_one_left (sq_nonneg _) (slabWeight_le_one _ _)

private theorem continuous_norm_slabMultiplier_fixed (f : L²) :
    Continuous (fun e => ‖slabMultiplier e f‖) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have h : Continuous (fun e => ∫ x, slabWeight e x * ‖f x‖ ^ 2) := by
    apply continuous_of_dominated (bound := fun x => ‖f x‖ ^ 2) (μ := (volume : Measure V))
    · intro e
      exact (continuous_slabWeight e).aestronglyMeasurable.mul hi.aestronglyMeasurable
    · intro e
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (slabWeight_nonneg _ _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (slabWeight_le_one _ _)
    · exact hi
    · exact Eventually.of_forall fun x => (continuous_slabWeight_direction x).mul continuous_const
  refine (Real.continuous_sqrt.comp h).congr fun e => ?_
  change Real.sqrt (∫ x, slabWeight e x * ‖f x‖ ^ 2) = ‖slabMultiplier e f‖
  rw [← norm_sq_slabMultiplier, Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 450000 in
private theorem continuous_norm_slabMultiplier :
    Continuous (fun z : L² × V => ‖slabMultiplier z.2 z.1‖) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ := (Metric.tendsto_nhds.mp (continuous_fst.tendsto z)) (ε / 2) (half_pos hε)
  have h₂ := (Metric.tendsto_nhds.mp
    (((continuous_norm_slabMultiplier_fixed z.1).comp continuous_snd).tendsto z)) (ε / 2) (half_pos hε)
  filter_upwards [h₁, h₂] with y hy hz
  change dist ‖slabMultiplier y.2 z.1‖ ‖slabMultiplier z.2 z.1‖ < ε / 2 at hz
  have hle : dist ‖slabMultiplier y.2 y.1‖ ‖slabMultiplier y.2 z.1‖ ≤ dist y.1 z.1 := by
    rw [Real.dist_eq, dist_eq_norm]
    calc
      _ ≤ ‖slabMultiplier y.2 y.1 - slabMultiplier y.2 z.1‖ := abs_norm_sub_norm_le _ _
      _ = ‖slabMultiplier y.2 (y.1 - z.1)‖ := congrArg norm (map_sub (slabMultiplier y.2) _ _).symm
      _ ≤ ‖y.1 - z.1‖ := norm_slabMultiplier_apply_le y.2 (y.1 - z.1)
  exact (dist_triangle _ ‖slabMultiplier y.2 z.1‖ _).trans_lt (by linarith [hle, hy, hz])

private theorem ae_nonzero_inner_of_unit {e : V} (he : ‖e‖ = 1) :
    ∀ᵐ x ∂(volume : Measure V), ⟪e, x⟫_ℝ ≠ 0 := by
  let L := (innerSL ℝ e).toLinearMap
  have hker : L.ker ≠ ⊤ := by
    intro h
    have hx : e ∈ L.ker := h ▸ Submodule.mem_top
    change ⟪e, e⟫_ℝ = 0 at hx
    rw [real_inner_self_eq_norm_sq, he] at hx
    norm_num at hx
  rw [ae_iff]
  simp only [not_not]
  exact (volume : Measure V).addHaar_submodule L.ker hker

private theorem slabMultiplier_sq_pos {f : L²} (hf : f ≠ 0) {e : V} (he : ‖e‖ = 1) :
    0 < ‖slabMultiplier e f‖ ^ 2 := by
  rw [norm_sq_slabMultiplier]
  by_contra! h
  have hnonneg (x : V) : 0 ≤ slabWeight e x * ‖f x‖ ^ 2 :=
    mul_nonneg (slabWeight_nonneg _ _) (sq_nonneg _)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg)
    (integrable_slabWeight_mul_sq e f)).1 (le_antisymm h (integral_nonneg hnonneg))
  apply hf
  apply Lp.ext
  filter_upwards [hzero, ae_nonzero_inner_of_unit he, Lp.coeFn_zero F 2 (volume : Measure V)] with x hx hne hz
  change slabWeight e x * ‖f x‖ ^ 2 = 0 at hx
  have hp : 0 < slabWeight e x := lt_min zero_lt_one (abs_pos.mpr hne)
  exact (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hp.ne'))).trans hz.symm

private theorem slabMultiplier_mass_le {r : ℝ} (hr : 0 ≤ r) (e : V) (f : L²) :
    ‖slabMultiplier e f‖ ^ 2 ≤ r * ‖f‖ ^ 2 + ∫ x in slabExterior e r, ‖f x‖ ^ 2 := by
  let d (x : V) := ‖f x‖ ^ 2
  let S := slabExterior e r
  have hs := measurableSet_slabExterior e r
  have hi : Integrable d := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  rw [norm_sq_slabMultiplier, ← integral_sq_norm_lp_eq f, ← integral_const_mul, ← integral_indicator hs,
    ← integral_add (hi.const_mul r) (hi.indicator hs)]
  refine integral_mono (integrable_slabWeight_mul_sq e f) ((hi.const_mul r).add (hi.indicator hs)) fun x => ?_
  change slabWeight e x * d x ≤ r * d x + S.indicator d x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact (mul_le_of_le_one_left (sq_nonneg _) (slabWeight_le_one _ _)).trans
      (le_add_of_nonneg_left (mul_nonneg hr (sq_nonneg _)))
  · rw [indicator_of_notMem hx, add_zero]
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (le_of_not_gt hx)) (sq_nonneg _)

/-- Compactness gives a common slab radius and a common exterior mass for
    every unit direction. A plane has zero volume, so a nonzero `L²`
    snapshot has positive weighted mass in every such direction. -/
theorem exists_uniform_slab_mass {A : Set L²} (hA : IsCompact A) (hzero : 0 ∉ A) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∀ f ∈ A, ∀ e : V, ‖e‖ = 1 →
      c ≤ ∫ x in slabExterior e r, ‖f x‖ ^ 2 := by
  let S := Metric.sphere (0 : V) 1
  let K := A ×ˢ S
  have hK : IsCompact K := hA.prod (isCompact_sphere (0 : V) 1)
  by_cases hne : K.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne (continuous_norm_slabMultiplier.pow 2).continuousOn
    let m := ‖slabMultiplier z.2 z.1‖ ^ 2
    have hpos : 0 < m := slabMultiplier_sq_pos (fun h => hzero (h ▸ hz.1)) (mem_sphere_zero_iff_norm.1 hz.2)
    obtain ⟨M, hM⟩ := hA.exists_bound_of_continuousOn continuous_id.continuousOn
    have hM₀ : 0 ≤ M := (norm_nonneg z.1).trans (hM z.1 hz.1)
    let r := (m / 2) / (M ^ 2 + 1)
    have hden : 0 < M ^ 2 + 1 := by positivity
    have hr : 0 < r := div_pos (half_pos hpos) hden
    have heq : r * (M ^ 2 + 1) = m / 2 := div_mul_cancel₀ _ hden.ne'
    refine ⟨r, hr, m / 2, half_pos hpos, fun f hf e he => ?_⟩
    have hmin' : m ≤ ‖slabMultiplier e f‖ ^ 2 :=
      isMinOn_iff.mp hmin (f, e) ⟨hf, mem_sphere_zero_iff_norm.2 he⟩
    have hsmall : r * ‖f‖ ^ 2 ≤ m / 2 := calc
      _ ≤ r * M ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM _ hf) _) hr.le
      _ ≤ r * (M ^ 2 + 1) := by gcongr; linarith
      _ = _ := heq
    linarith only [hmin', slabMultiplier_mass_le hr.le e f, hsmall]
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun f hf e he => ?_⟩
    exact (hne ⟨(f, e), hf, mem_sphere_zero_iff_norm.2 he⟩).elim

end SlabMass

section FourierSlabs

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "L²" => Lp F 2 (volume : Measure V)

/-- The same constants work for the spatial and Fourier snapshots of a
    compact family separated from zero. -/
theorem exists_uniform_spatial_frequency_slab_mass {A : Set L²} (hA : IsCompact A) (hzero : 0 ∉ A) :
    ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∀ f ∈ A, ∀ e : V, ‖e‖ = 1 →
      c ≤ (∫ x in slabExterior e r, ‖f x‖ ^ 2) ∧
        c ≤ (∫ ξ in slabExterior e r, ‖(𝓕 f) ξ‖ ^ 2) := by
  let U := Lp.fourierTransformₗᵢ V F
  have hK := hA.union (hA.image U.continuous)
  have hne : 0 ∉ A ∪ U '' A := by
    rintro (hA₀ | ⟨f, hf, hUf⟩)
    · exact hzero hA₀
    · exact hzero ((norm_eq_zero.mp (by rw [← U.norm_map f, hUf, norm_zero])) ▸ hf)
  obtain ⟨r, hr, c, hc, h⟩ := exists_uniform_slab_mass hK hne
  exact ⟨r, hr, c, hc, fun f hf e he =>
    ⟨h f (Or.inl hf) e he, h (U f) (Or.inr ⟨f, hf, rfl⟩) e he⟩⟩

end FourierSlabs

section AffineEscape

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "L²" => Lp F 2 (volume : Measure V)
local notation "Eₗ" => (V →L[ℝ] V)

omit [NormedSpace ℝ F] in
private theorem setIntegral_sq_norm_pullback {A : Eₗ}
    (hA : MeasurePreserving A (volume : Measure V) volume) (hEmb : MeasurableEmbedding A)
    {s : Set V} (hs : MeasurableSet s) (f : L²) :
    (∫ x in A ⁻¹' s, ‖Lp.compMeasurePreserving A hA f x‖ ^ 2) = ∫ y in s, ‖f y‖ ^ 2 := by
  rw [← integral_indicator (hA.measurable hs), ← integral_indicator hs]
  calc
    _ = ∫ x, s.indicator (fun y => ‖f y‖ ^ 2) (A x) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving f hA] with x hx
      change Lp.compMeasurePreserving A hA f x = f (A x) at hx
      by_cases h : A x ∈ s
      · rw [indicator_of_mem (show x ∈ A ⁻¹' s from h), indicator_of_mem h, hx]
      · rw [indicator_of_notMem (show x ∉ A ⁻¹' s from h), indicator_of_notMem h]
    _ = _ := hA.integral_comp hEmb _

omit [NormedSpace ℝ F] in
/-- A small spatial tail of a measure-preserving pullback bounds its inverse
    by the common slab constants. This argument uses an adjoint test vector. -/
theorem inverse_norm_le_of_small_pullback_tail {A B : Eₗ}
    (hBA : B.comp A = ContinuousLinearMap.id ℝ V)
    (hA : MeasurePreserving A (volume : Measure V) volume) (hEmb : MeasurableEmbedding A)
    (f : L²) {radius r c : ℝ} (hradius : 0 ≤ radius) (hr : 0 < r)
    (hslab : ∀ e : V, ‖e‖ = 1 → c ≤ ∫ y in slabExterior e r, ‖f y‖ ^ 2)
    (htail : (∫ x in {x | radius < ‖x‖}, ‖Lp.compMeasurePreserving A hA f x‖ ^ 2) < c) :
    ‖B‖ ≤ radius / r := by
  have hB : ‖B.adjoint‖ ≤ radius / r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hradius hr.le)
    intro d
    by_contra! h
    let C := ‖B.adjoint d‖
    let e := C⁻¹ • B.adjoint d
    have hC : 0 < C := (mul_nonneg (div_nonneg hradius hr.le) (norm_nonneg d)).trans_lt h
    have he : ‖e‖ = 1 := by
      change ‖C⁻¹ • B.adjoint d‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
      change C⁻¹ * C = 1
      exact inv_mul_cancel₀ hC.ne'
    have hscale : radius * ‖d‖ < r * C := calc
      _ = r * (radius / r * ‖d‖) := by rw [← mul_assoc, mul_div_cancel₀ _ hr.ne']
      _ < _ := mul_lt_mul_of_pos_left h hr
    have hsub : A ⁻¹' slabExterior e r ⊆ {x | radius < ‖x‖} := by
      intro x hx
      have hId : B (A x) = x := congrArg (fun L : Eₗ => L x) hBA
      have hp : |⟪e, A x⟫_ℝ| = C⁻¹ * |⟪d, x⟫_ℝ| := by
        change |⟪C⁻¹ • B.adjoint d, A x⟫_ℝ| = _
        rw [real_inner_smul_left, B.adjoint_inner_left, hId, abs_mul, abs_of_pos (inv_pos.mpr hC)]
      have hsl : r < |⟪e, A x⟫_ℝ| := hx
      rw [hp, ← div_eq_inv_mul] at hsl
      have hb := hscale.trans (((lt_div_iff₀ hC).1 hsl).trans_le (abs_real_inner_le_norm d x))
      exact lt_of_not_ge fun hn => hb.not_ge (by
        simpa only [mul_comm radius] using mul_le_mul_of_nonneg_left hn (norm_nonneg d))
    let u := Lp.compMeasurePreserving A hA f
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
    apply htail.not_ge
    calc
      c ≤ ∫ y in slabExterior e r, ‖f y‖ ^ 2 := hslab e he
      _ = ∫ x in A ⁻¹' slabExterior e r, ‖u x‖ ^ 2 :=
        (setIntegral_sq_norm_pullback hA hEmb (measurableSet_slabExterior _ _) f).symm
      _ ≤ _ := setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall hsub)
  simpa only [(ContinuousLinearMap.adjoint : Eₗ ≃ₗᵢ⋆[ℝ] Eₗ).norm_map] using hB

end AffineEscape

section AffineFourierPullback

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "L²" => Lp F 2 (volume : Measure V)
local notation "Eₗ" => (V →L[ℝ] V)

private theorem adjoint_inverse_comp (A : V ≃L[ℝ] V) :
    A.toContinuousLinearMap.adjoint.comp A.symm.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ V := by
  have h : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap = ContinuousLinearMap.id ℝ V := by
    apply ContinuousLinearMap.ext
    exact A.symm_apply_apply
  rw [← ContinuousLinearMap.adjoint_comp, h, ContinuousLinearMap.adjoint_id]

private noncomputable def inverseAdjointFrame (A : V ≃L[ℝ] V) : V ≃L[ℝ] V where
  toLinearEquiv :=
    { toLinearMap := A.symm.toContinuousLinearMap.adjoint.toLinearMap
      invFun := A.toContinuousLinearMap.adjoint
      left_inv := fun x => congrArg (fun L : Eₗ => L x) (adjoint_inverse_comp A)
      right_inv := fun x => congrArg (fun L : Eₗ => L x) (adjoint_inverse_comp A.symm) }
  continuous_toFun := A.symm.toContinuousLinearMap.adjoint.continuous
  continuous_invFun := A.toContinuousLinearMap.adjoint.continuous

omit [CompleteSpace F] in
private theorem fourier_schwartz_affine_pullback (A : V ≃L[ℝ] V)
    (hA : MeasurePreserving A (volume : Measure V) volume) (g : 𝓢(V, F)) (ξ : V) :
    (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A g)) ξ =
      (𝓕 g) (A.symm.toContinuousLinearMap.adjoint ξ) := by
  let gA := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A g
  let η := A.symm.toContinuousLinearMap.adjoint ξ
  change ((𝓕 gA : 𝓢(V, F)) : V → F) ξ = ((𝓕 g : 𝓢(V, F)) : V → F) η
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  let J (y : V) := 𝐞 (-⟪y, η⟫_ℝ) • g y
  change _ = ∫ y, J y
  rw [← hA.integral_comp A.toHomeomorph.measurableEmbedding J]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have h : ⟪A x, η⟫_ℝ = ⟪x, ξ⟫_ℝ := by
    rw [show ⟪A x, η⟫_ℝ = ⟪A.symm (A x), ξ⟫_ℝ from
      A.symm.toContinuousLinearMap.adjoint_inner_right (A x) ξ, A.symm_apply_apply]
  simp only [J, h, gA, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]

/-- The Fourier covariance of a measure-preserving spatial pullback extends
    to `L²`. The frequency argument is transported by the inverse adjoint. -/
theorem fourierLp_affine_pullback (A : V ≃L[ℝ] V)
    (hA : MeasurePreserving A (volume : Measure V) volume)
    (hη : MeasurePreserving A.symm.toContinuousLinearMap.adjoint (volume : Measure V) volume)
    (f : L²) :
    𝓕 (Lp.compMeasurePreserving A hA f) =
      Lp.compMeasurePreserving A.symm.toContinuousLinearMap.adjoint hη (𝓕 f) := by
  let U := Lp.compMeasurePreservingₗᵢ ℂ A hA (E := F) (p := (2 : ℝ≥0∞))
  let B := Lp.compMeasurePreservingₗᵢ ℂ A.symm.toContinuousLinearMap.adjoint hη (E := F) (p := (2 : ℝ≥0∞))
  let T := Lp.fourierTransformₗᵢ V F
  let S := SchwartzMap.toLpCLM ℂ F 2 (volume : Measure V)
  have hdense : DenseRange S := SchwartzMap.denseRange_toLpCLM (by norm_num)
  change T (U f) = B (T f)
  refine hdense.induction_on (p := fun f => T (U f) = B (T f)) f
    (isClosed_eq (T.continuous.comp U.continuous) (B.continuous.comp T.continuous)) ?_
  intro g
  let gA := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A g
  let ĝ : 𝓢(V, F) := 𝓕 g
  let pB := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (inverseAdjointFrame A) ĝ
  have h1 : U (g.toLp 2 volume) = gA.toLp 2 volume := by
    change Lp.compMeasurePreserving A hA ((g.memLp 2 volume).toLp g) = _
    rw [Lp.toLp_compMeasurePreserving (g.memLp 2 volume) hA]
    rfl
  have h2 : B (ĝ.toLp 2 volume) = pB.toLp 2 volume := by
    change Lp.compMeasurePreserving A.symm.toContinuousLinearMap.adjoint hη
      ((ĝ.memLp 2 volume).toLp ĝ) = _
    rw [Lp.toLp_compMeasurePreserving (ĝ.memLp 2 volume) hη]
    rfl
  have ht (q : 𝓢(V, F)) : T (q.toLp 2 volume) = (𝓕 q).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq q
  have heq : (𝓕 gA) = pB := by
    ext x
    exact fourier_schwartz_affine_pullback A hA g x
  change T (U (g.toLp 2 volume)) = B (T (g.toLp 2 volume))
  rw [h1, ht, ht, h2, heq]

/-- The spatial tail controls the inverse frame and the frequency tail
    controls the forward frame for determinant-one pullbacks. -/
theorem affineFrame_bounds_of_small_phaseSpace_tails (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (f : L²)
    {Rₓ Rξ r c : ℝ} (hRₓ : 0 ≤ Rₓ) (hRξ : 0 ≤ Rξ) (hr : 0 < r)
    (hslab : ∀ e : V, ‖e‖ = 1 → c ≤ (∫ x in slabExterior e r, ‖f x‖ ^ 2) ∧
      c ≤ (∫ ξ in slabExterior e r, ‖(𝓕 f) ξ‖ ^ 2))
    (hspace : (∫ x in {x | Rₓ < ‖x‖},
      ‖Lp.compMeasurePreserving A (affine_measurePreserving_of_det_one A hdet) f x‖ ^ 2) < c)
    (hfreq : (∫ ξ in {ξ | Rξ < ‖ξ‖},
      ‖(𝓕 (Lp.compMeasurePreserving A (affine_measurePreserving_of_det_one A hdet) f)) ξ‖ ^ 2) < c) :
    ‖A.symm.toContinuousLinearMap‖ ≤ Rₓ / r ∧ ‖A.toContinuousLinearMap‖ ≤ Rξ / r := by
  have hA := affine_measurePreserving_of_det_one A hdet
  have hη := affine_inverse_adjoint_measurePreserving_of_det_one A hdet
  have hBA : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap = ContinuousLinearMap.id ℝ V :=
    ContinuousLinearMap.ext A.symm_apply_apply
  refine ⟨inverse_norm_le_of_small_pullback_tail hBA hA A.toHomeomorph.measurableEmbedding f hRₓ hr
    (fun e he => (hslab e he).1) hspace, ?_⟩
  rw [fourierLp_affine_pullback A hA hη] at hfreq
  have h := inverse_norm_le_of_small_pullback_tail (adjoint_inverse_comp A) hη
    (inverseAdjointFrame A).toHomeomorph.measurableEmbedding (𝓕 f) hRξ hr
    (fun e he => (hslab e he).2) hfreq
  simpa only [(ContinuousLinearMap.adjoint : Eₗ ≃ₗᵢ⋆[ℝ] Eₗ).norm_map] using h

/-- Uniform tightness of the determinant-one pullbacks gives a common bound
    on both frame norms when the original snapshots have compact nonzero closure. -/
theorem exists_uniform_affineFrame_norm_bounds {ι : Type*} {u : ι → L²} {A : ι → V ≃L[ℝ] V}
    (hdet : ∀ i, LinearMap.det (A i).toLinearEquiv.toLinearMap = 1)
    (hcompact : IsCompact (closure (range u))) (hne : 0 ∉ closure (range u))
    (hspace : ∀ ε > (0 : ℝ), ∃ Rₓ ≥ (0 : ℝ), ∀ i, (∫ x in {x | Rₓ < ‖x‖},
      ‖Lp.compMeasurePreserving (A i) (affine_measurePreserving_of_det_one (A i) (hdet i)) (u i) x‖ ^ 2) < ε)
    (hfreq : ∀ ε > (0 : ℝ), ∃ Rξ ≥ (0 : ℝ), ∀ i, (∫ ξ in {ξ | Rξ < ‖ξ‖},
      ‖(𝓕 (Lp.compMeasurePreserving (A i) (affine_measurePreserving_of_det_one (A i) (hdet i)) (u i))) ξ‖ ^ 2) < ε) :
    ∃ C ≥ (0 : ℝ), ∀ i, ‖(A i).toContinuousLinearMap‖ ≤ C ∧ ‖(A i).symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨r, hr, c, hc, hmass⟩ := exists_uniform_spatial_frequency_slab_mass hcompact hne
  obtain ⟨Rx, hx₀, hx⟩ := hspace c hc
  obtain ⟨Rξ, hξ₀, hξ⟩ := hfreq c hc
  refine ⟨max (Rx / r) (Rξ / r), (div_nonneg hx₀ hr.le).trans (le_max_left _ _), fun i => ?_⟩
  obtain ⟨hinv, hforw⟩ := affineFrame_bounds_of_small_phaseSpace_tails (A i) (hdet i) (u i) hx₀ hξ₀ hr
    (hmass (u i) (subset_closure (mem_range_self i))) (hx i) (hξ i)
  exact ⟨hforw.trans (le_max_right _ _), hinv.trans (le_max_left _ _)⟩

end AffineFourierPullback

end NavierStokes
