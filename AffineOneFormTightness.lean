import AffineSlabBounds

/-!
# Affine tightness from two transverse polarization bounds

Represent a one-form by its three scalar `L²` components. A direction in
the polarization plane of the pulled-back packet can be chosen so its image
lies in the original polarization plane. The two lower bounds then give a
scalar readout that retains mass and inherits both tightness estimates.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" => Lp ℂ 2 (volume : Measure V)

abbrev AffinePacketComponents := Fin 3 → L²

/-- The scalar component of a packet in a spatial direction. -/
noncomputable def affineDirectionComponent (e : V) (u : AffinePacketComponents) : L² :=
  ∑ i, e i • u i

private noncomputable def affineDirectionComponentCLM (u : AffinePacketComponents) : V →L[ℝ] L² :=
  ∑ i, (EuclideanSpace.proj i : V →L[ℝ] ℝ).smulRight (u i)

private theorem affineDirectionComponentCLM_apply (u : AffinePacketComponents) (e : V) :
    affineDirectionComponentCLM u e = affineDirectionComponent e u := by
  simp only [affineDirectionComponentCLM, affineDirectionComponent, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  rfl

theorem affineDirectionComponent_sum_smul {κ : Type*} (J : Finset κ) (r : κ → ℝ) (b : κ → V)
    (u : AffinePacketComponents) :
    affineDirectionComponent (∑ i ∈ J, r i • b i) u = ∑ i ∈ J, r i • affineDirectionComponent (b i) u := by
  rw [← affineDirectionComponentCLM_apply]
  simp only [map_sum, map_smul, affineDirectionComponentCLM_apply]

private theorem norm_euclidean_coordinate_le (e : V) (j : Fin 3) : ‖e j‖ ≤ ‖e‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.single_le_sum (fun i _ => sq_nonneg ‖e i‖) (Finset.mem_univ j)

theorem norm_affineDirectionComponent_le (e : V) (u : AffinePacketComponents) :
    ‖affineDirectionComponent e u‖ ≤ 3 * ‖e‖ * ‖u‖ := by
  calc
    _ ≤ ∑ i, ‖e i • u i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3, ‖e‖ * ‖u‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_euclidean_coordinate_le e i) (norm_le_pi_norm u i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Fin.sum_univ_three]; ring

theorem continuous_affineDirectionComponent :
    Continuous (fun p : V × AffinePacketComponents => affineDirectionComponent p.1 p.2) :=
  continuous_finset_sum _ fun i _ => ((EuclideanSpace.proj i : V →L[ℝ] ℝ).continuous.comp continuous_fst).smul
    ((continuous_apply i).comp continuous_snd)

private noncomputable def affineScalarPullback (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) : L² →ₗᵢ[ℝ] L² :=
  Lp.compMeasurePreservingₗᵢ ℝ A (affine_measurePreserving_of_det_one A hdet)

/-- The three components of `Aᵀ u(A x)`, with the pullback understood in `L²`. -/
noncomputable def affineOneFormComponents (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (u : AffinePacketComponents) : AffinePacketComponents :=
  fun i => affineDirectionComponent (A (EuclideanSpace.single i 1)) (fun j => affineScalarPullback A hdet (u j))

theorem affineDirectionComponent_oneForm (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (u : AffinePacketComponents) (e : V) :
    affineDirectionComponent e (affineOneFormComponents A hdet u) =
      Lp.compMeasurePreserving A (affine_measurePreserving_of_det_one A hdet) (affineDirectionComponent (A e) u) := by
  let U := affineScalarPullback A hdet
  let D := affineDirectionComponentCLM (fun j => U (u j))
  have hb : (∑ i : Fin 3, e i • EuclideanSpace.single i 1) = e := by
    ext j
    change (EuclideanSpace.proj j : V →L[ℝ] ℝ) (∑ i : Fin 3, e i • EuclideanSpace.single i 1) = e j
    simp only [map_sum, map_smul]
    change (∑ i : Fin 3, e i * (PiLp.single (β := fun _ : Fin 3 => ℝ) (2 : ℝ≥0∞) i (1 : ℝ)).ofLp j) = e j
    simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hA : (∑ i : Fin 3, e i • A (EuclideanSpace.single i 1)) = A e := by
    calc
      _ = A (∑ i : Fin 3, e i • EuclideanSpace.single i 1) := by simp only [map_sum, map_smul]
      _ = _ := congrArg A hb
  calc
    _ = ∑ i, e i • D (A (EuclideanSpace.single i 1)) := by
      simp only [D, affineDirectionComponentCLM_apply]
      rfl
    _ = D (∑ i : Fin 3, e i • A (EuclideanSpace.single i 1)) := by simp only [map_sum, map_smul]
    _ = D (A e) := congrArg D hA
    _ = U (affineDirectionComponent (A e) u) := by
      simp only [D, affineDirectionComponentCLM_apply, affineDirectionComponent, map_sum, map_smul]
    _ = _ := rfl

theorem real_smul_scalarPacketL2 (r : ℝ) (v : L²) : r • v = (r : ℂ) • v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul r v, Lp.coeFn_smul (r : ℂ) v] with x h₁ h₂
  simp only [Pi.smul_apply] at h₁ h₂
  rw [h₁, h₂]
  rfl

theorem fourier_affineDirectionComponent (e : V) (u : AffinePacketComponents) :
    𝓕 (affineDirectionComponent e u) = affineDirectionComponent e (fun i => 𝓕 (u i)) := by
  let F := Lp.fourierTransformₗᵢ V ℂ
  change F (∑ i, e i • u i) = ∑ i, e i • F (u i)
  simp only [real_smul_scalarPacketL2, map_sum, map_smul]

/-- A unit direction in the pulled-back polarization plane can be chosen
    to have its frame image in the original polarization plane. -/
theorem exists_unit_direction_in_both_polarization_planes (A : V ≃L[ℝ] V) (n m : V) :
    ∃ k : V, ‖k‖ = 1 ∧ ⟪m, k⟫_ℝ = 0 ∧ ⟪n, A k⟫_ℝ = 0 := by
  let L : V →ₗ[ℝ] ℝ × ℝ := (((innerSL ℝ m).prod ((innerSL ℝ n).comp A.toContinuousLinearMap))).toLinearMap
  have hD : Module.finrank ℝ V = 3 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  have hR : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  have hdim := L.finrank_range_add_finrank_ker
  have hrange := Submodule.finrank_le L.range
  have hker : L.ker ≠ ⊥ := by
    intro h
    have hz := Submodule.finrank_eq_zero.2 h
    omega
  obtain ⟨k, hk, hk₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk₀
  have hz := LinearMap.mem_ker.mp hk
  have hmk : ⟪m, k⟫_ℝ = 0 := congrArg Prod.fst hz
  have hnk : ⟪n, A k⟫_ℝ = 0 := congrArg Prod.snd hz
  refine ⟨‖k‖⁻¹ • k, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hkpos.le), inv_mul_cancel₀ hkpos.ne']
  · rw [real_inner_smul_right, hmk, mul_zero]
  · rw [map_smul, real_inner_smul_right, hnk, mul_zero]

private theorem ae_affineDirectionComponent (e : V) (u : AffinePacketComponents) :
    (fun x => affineDirectionComponent e u x) =ᵐ[(volume : Measure V)] fun x => ∑ j, e j • u j x := by
  let f (i : Fin 3) : L² := e i • u i
  change ((∑ i, f i : L²) : V → ℂ) =ᵐ[(volume : Measure V)] fun x => ∑ j, e j • u j x
  simp only [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (f 0 + f 1) (f 2), Lp.coeFn_add (f 0) (f 1),
    Lp.coeFn_smul (e 0) (u 0), Lp.coeFn_smul (e 1) (u 1), Lp.coeFn_smul (e 2) (u 2)] with x h₀ h₁ h₂ h₃ h₄
  simp only [Pi.add_apply] at h₀ h₁
  rw [h₀, h₁]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h₂ h₃) h₄

private theorem integral_sq_affineDirectionComponent_le (e : V) (u : AffinePacketComponents) (S : Set V) :
    (∫ x in S, ‖affineDirectionComponent e u x‖ ^ 2) ≤
      (3 * ‖e‖ ^ 2) * ∑ j, ∫ x in S, ‖u j x‖ ^ 2 := by
  have hInt (v : L²) : Integrable (fun x => ‖v x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hsum : IntegrableOn (fun x => ∑ j : Fin 3, ‖u j x‖ ^ 2) S :=
    integrable_finset_sum _ fun j _ => (hInt (u j)).integrableOn
  have hpoint : ∀ᵐ x ∂(volume : Measure V), ‖affineDirectionComponent e u x‖ ^ 2 ≤
      (3 * ‖e‖ ^ 2) * ∑ j : Fin 3, ‖u j x‖ ^ 2 := by
    filter_upwards [ae_affineDirectionComponent e u] with x hx
    rw [hx]
    calc
      _ ≤ (∑ j : Fin 3, ‖e j • u j x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ 3 * ∑ j : Fin 3, ‖e j • u j x‖ ^ 2 := by
        simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun j => ‖e j • u j x‖) (fun _ => (1 : ℝ))
      _ ≤ 3 * ∑ j : Fin 3, ‖e‖ ^ 2 * ‖u j x‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro j _
        change ‖(e j : ℂ) * u j x‖ ^ 2 ≤ _
        rw [norm_mul, Complex.norm_real, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_euclidean_coordinate_le e j) 2) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]
  calc
    _ ≤ ∫ x in S, (3 * ‖e‖ ^ 2) * ∑ j : Fin 3, ‖u j x‖ ^ 2 :=
      integral_mono_ae (hInt (affineDirectionComponent e u)).integrableOn (hsum.const_mul _)
        (ae_restrict_of_ae hpoint)
    _ = _ := by
      rw [integral_const_mul, integral_finset_sum _ (fun j _ => (hInt (u j)).integrableOn)]

private theorem exists_uniform_tail_affineDirectionComponent {ι : Type*} {z : ι → AffinePacketComponents}
    {q : ι → V} {B : ℝ} (hq : ∀ i, ‖q i‖ ≤ B)
    (htail : ∀ ε > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ i j, (∫ x in {x | R < ‖x‖}, ‖z i j x‖ ^ 2) < ε) :
    ∀ ε > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ i, (∫ x in {x | R < ‖x‖}, ‖affineDirectionComponent (q i) (z i) x‖ ^ 2) < ε := by
  intro ε hε
  let δ := ε / (9 * B ^ 2 + 1)
  have hden : 0 < 9 * B ^ 2 + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨R, hR, h⟩ := htail δ hδ
  refine ⟨R, hR, fun i => (integral_sq_affineDirectionComponent_le (q i) (z i) _).trans_lt ?_⟩
  let S : Set V := {x | R < ‖x‖}
  have hsum : (∑ j : Fin 3, ∫ x in S, ‖z i j x‖ ^ 2) ≤ 3 * δ := by
    calc
      _ ≤ ∑ _ : Fin 3, δ := Finset.sum_le_sum fun j _ => (h i j).le
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  have hq₂ := pow_le_pow_left₀ (norm_nonneg (q i)) (hq i) 2
  calc
    _ ≤ (3 * B ^ 2) * (3 * δ) := mul_le_mul (mul_le_mul_of_nonneg_left hq₂ (by norm_num)) hsum
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (by positivity)
    _ = 9 * B ^ 2 * δ := by ring
    _ < ε := by
      dsimp only [δ]
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ hden).2 (by nlinarith only [hε])

/-- Spatial and frequency tightness of the pulled-back one-forms controls
    both frame norms. The polarization hypotheses are absolute lower bounds
    on the two transverse planes, before and after pullback. -/
theorem exists_uniform_affineOneForm_frame_bounds {ι : Type*}
    {u : ι → AffinePacketComponents} {A : ι → V ≃L[ℝ] V} {normalBefore normalAfter : ι → V}
    (hdet : ∀ i, LinearMap.det (A i).toLinearEquiv.toLinearMap = 1)
    (hcompact : IsCompact (closure (range u))) {pre post : ℝ} (hpre : 0 < pre) (hpost : 0 < post)
    (hBefore : ∀ i e, ‖e‖ = 1 → ⟪normalBefore i, e⟫_ℝ = 0 → pre ≤ ‖affineDirectionComponent e (u i)‖)
    (hAfter : ∀ i k, ‖k‖ = 1 → ⟪normalAfter i, k⟫_ℝ = 0 →
      post ≤ ‖affineDirectionComponent k (affineOneFormComponents (A i) (hdet i) (u i))‖)
    (hspace : ∀ ε > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ i j, (∫ x in {x | R < ‖x‖},
      ‖affineOneFormComponents (A i) (hdet i) (u i) j x‖ ^ 2) < ε)
    (hfreq : ∀ ε > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ i j, (∫ x in {x | R < ‖x‖},
      ‖(𝓕 (affineOneFormComponents (A i) (hdet i) (u i) j)) x‖ ^ 2) < ε) :
    ∃ C ≥ (0 : ℝ), ∀ i, ‖(A i).toContinuousLinearMap‖ ≤ C ∧ ‖(A i).symm.toContinuousLinearMap‖ ≤ C := by
  choose k hk hkplane hAkplane using fun i =>
    exists_unit_direction_in_both_polarization_planes (A i) (normalBefore i) (normalAfter i)
  let length (i : ι) := ‖A i (k i)‖
  have hlen₀ (i : ι) : 0 < length i := by
    apply norm_pos_iff.mpr
    intro hz
    have hh : k i = 0 := (A i).injective (by simpa using hz)
    simpa [hh] using hk i
  let e (i : ι) := (length i)⁻¹ • A i (k i)
  let q (i : ι) := (length i)⁻¹ • k i
  let g (i : ι) := affineDirectionComponent (e i) (u i)
  let z (i : ι) := affineOneFormComponents (A i) (hdet i) (u i)
  have he (i : ι) : ‖e i‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hlen₀ i).le)]
    exact inv_mul_cancel₀ (hlen₀ i).ne'
  have heplane (i : ι) : ⟪normalBefore i, e i⟫_ℝ = 0 := by
    dsimp only [e]
    rw [real_inner_smul_right, hAkplane, mul_zero]
  have hg (i : ι) : pre ≤ ‖g i‖ := hBefore i _ (he i) (heplane i)
  obtain ⟨M₀, hM₀⟩ := hcompact.exists_bound_of_continuousOn continuous_id.continuousOn
  let M := max 1 M₀
  have hu (i : ι) : ‖u i‖ ≤ M :=
    (hM₀ (u i) (subset_closure (mem_range_self i))).trans (le_max_right _ _)
  have hlen (i : ι) : post ≤ 3 * length i * M := by
    have h := hAfter i (k i) (hk i) (hkplane i)
    rw [affineDirectionComponent_oneForm, Lp.norm_compMeasurePreserving] at h
    exact h.trans ((norm_affineDirectionComponent_le (A i (k i)) (u i)).trans
      (mul_le_mul_of_nonneg_left (hu i) (by positivity)))
  let B := 3 * M / post
  have hq (i : ι) : ‖q i‖ ≤ B := by
    dsimp only [q, B]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hlen₀ i).le), hk i, mul_one, ← one_div]
    apply (div_le_div_iff₀ (hlen₀ i) hpost).2
    simpa only [one_mul, mul_right_comm 3 M (length i)] using hlen i
  have hreadout (i : ι) : Lp.compMeasurePreserving (A i) (affine_measurePreserving_of_det_one (A i) (hdet i)) (g i) =
      affineDirectionComponent (q i) (z i) := by
    have heq : A i (q i) = e i := by simp only [q, e, map_smul]
    change _ = affineDirectionComponent (q i) (affineOneFormComponents (A i) (hdet i) (u i))
    rw [affineDirectionComponent_oneForm, heq]
  let P : V × AffinePacketComponents → L² := fun w => affineDirectionComponent w.1 w.2
  let S := P '' (Metric.sphere (0 : V) 1 ×ˢ closure (range u))
  let S₁ := S ∩ {f : L² | pre ≤ ‖f‖}
  have hS : IsCompact S := ((isCompact_sphere (0 : V) 1).prod hcompact).image continuous_affineDirectionComponent
  have hS₁ : IsCompact S₁ := hS.inter_right (isClosed_le continuous_const continuous_norm)
  have hsub : range g ⊆ S₁ := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨(e i, u i), ⟨mem_sphere_zero_iff_norm.2 (he i), subset_closure (mem_range_self i)⟩, rfl⟩, hg i⟩
  have hzero : (0 : L²) ∉ closure (range g) := by
    intro h
    have hmem := (closure_minimal hsub hS₁.isClosed) h
    exact not_le_of_gt hpre (by simpa using hmem.2)
  have hx := exists_uniform_tail_affineDirectionComponent hq hspace
  have hξ := exists_uniform_tail_affineDirectionComponent hq hfreq
  refine exists_uniform_affineFrame_norm_bounds hdet (hS₁.closure_of_subset hsub) hzero ?_ ?_
  · intro ε hε
    obtain ⟨R, hR, ht⟩ := hx ε hε
    refine ⟨R, hR, fun i => ?_⟩
    rw [hreadout i]
    exact ht i
  · intro ε hε
    obtain ⟨R, hR, ht⟩ := hξ ε hε
    refine ⟨R, hR, fun i => ?_⟩
    rw [hreadout i, fourier_affineDirectionComponent]
    exact ht i

/-- Bounds on an affine frame and its inverse give ellipticity of the
    one-form kinetic metric. -/
theorem affineOneFormMetric_bounds_of_frame_bounds (A : V ≃L[ℝ] V) {C : ℝ}
    (hC : 0 < C) (hA : ‖A.toContinuousLinearMap‖ ≤ C) (hInv : ‖A.symm.toContinuousLinearMap‖ ≤ C) (v : V) :
    C⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ ‖A.symm.toContinuousLinearMap.adjoint v‖ ^ 2 ∧
      ‖A.symm.toContinuousLinearMap.adjoint v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
  let B := A.toContinuousLinearMap
  let D := A.symm.toContinuousLinearMap
  have hBD : B.adjoint.comp D.adjoint = ContinuousLinearMap.id ℝ V := by
    have h : D.comp B = ContinuousLinearMap.id ℝ V := ContinuousLinearMap.ext A.symm_apply_apply
    rw [← ContinuousLinearMap.adjoint_comp, h, ContinuousLinearMap.adjoint_id]
  have hAdj (L : V →L[ℝ] V) : ‖L.adjoint‖ = ‖L‖ :=
    (ContinuousLinearMap.adjoint : (V →L[ℝ] V) ≃ₗᵢ⋆[ℝ] (V →L[ℝ] V)).norm_map L
  have hlow : ‖v‖ ≤ C * ‖D.adjoint v‖ := by
    have hv : B.adjoint (D.adjoint v) = v := congrArg (fun L : V →L[ℝ] V => L v) hBD
    exact (hv ▸ B.adjoint.le_opNorm (D.adjoint v)).trans
      (mul_le_mul_of_nonneg_right ((hAdj B).trans_le hA) (norm_nonneg _))
  have hlow' : C⁻¹ * ‖v‖ ≤ ‖D.adjoint v‖ := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using hlow)
  have hhi : ‖D.adjoint v‖ ≤ C * ‖v‖ :=
    (D.adjoint.le_opNorm v).trans (mul_le_mul_of_nonneg_right ((hAdj D).trans_le hInv) (norm_nonneg _))
  refine ⟨?_, ?_⟩
  · simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hC.le) (norm_nonneg v)) hlow' 2
  · simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (D.adjoint v)) hhi 2

end NavierStokes
