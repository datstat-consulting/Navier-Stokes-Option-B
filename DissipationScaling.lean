import EnergyBudget
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dissipation in a parabolically normalized chart

A determinant-one affine change of spatial variables contributes only the
parabolic spatial Jacobian. The squared derivatives also carry the bounded
distortion of the linear part of the chart.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

noncomputable def affinePosition (scale : ℝ) (center : Space) (A : Space ≃L[ℝ] Space)
    (y : Space) : Space := scale⁻¹ • A y + center

noncomputable def affineVelocity (scale : ℝ) (center : Space) (A : Space ≃L[ℝ] Space)
    (w : Space → Space) (y : Space) : Space := scale⁻¹ • w (affinePosition scale center A y)

noncomputable def affineGradientBound (A : Space ≃L[ℝ] Space) : ℝ :=
  ∑ j : Fin 3, squaredSpeed (A (basis j))

theorem affineGradientBound_nonneg (A : Space ≃L[ℝ] Space) : 0 ≤ affineGradientBound A :=
  Finset.sum_nonneg fun j _ => squaredSpeed_nonneg (A (basis j))

private theorem affinePosition_hasFDerivAt (scale : ℝ) (center : Space)
    (A : Space ≃L[ℝ] Space) (y : Space) :
    HasFDerivAt (affinePosition scale center A) (scale⁻¹ • A.toContinuousLinearMap) y :=
  (scale⁻¹ • A.toContinuousLinearMap).hasFDerivAt.add_const center

theorem smooth_affineVelocity {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (scale : ℝ) (center : Space) (A : Space ≃L[ℝ] Space) :
    ContDiff ℝ ∞ (affineVelocity scale center A w) := by
  have hlin : ContDiff ℝ ∞ (fun y : Space => scale⁻¹ • A y) := (scale⁻¹ • A.toContinuousLinearMap).contDiff
  have hpos : ContDiff ℝ ∞ (affinePosition scale center A) := hlin.add contDiff_const
  exact (contDiff_const (c := scale⁻¹)).smul (hw.comp hpos)

private theorem affineVelocity_partial {w : Space → Space} (hw : Differentiable ℝ w)
    (scale : ℝ) (center : Space) (A : Space ≃L[ℝ] Space) (y : Space) (i j : Fin 3) :
    coordinateDerivative j (fun z => affineVelocity scale center A w z i) y =
      scale⁻¹ ^ 2 * ∑ k : Fin 3, A (basis j) k *
        coordinateDerivative k (fun x => w x i) (affinePosition scale center A y) := by
  let x := affinePosition scale center A y
  let P : Space →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hn := ((hw x).hasFDerivAt.comp y (affinePosition_hasFDerivAt scale center A y)).const_smul scale⁻¹
  have hproj : HasFDerivAt (fun z => affineVelocity scale center A w z i)
      (P.comp (scale⁻¹ • (fderiv ℝ w x).comp (scale⁻¹ • A.toContinuousLinearMap))) y :=
    P.hasFDerivAt.comp y hn
  have hcomp (k : Fin 3) : coordinateDerivative k (fun p => w p i) x = (fderiv ℝ w x (basis k)) i := by
    have h := (P.hasFDerivAt.comp x (hw x).hasFDerivAt).fderiv
    change fderiv ℝ (fun p => w p i) x = _ at h
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (basis k)) h
  have hdecompose : A (basis j) = ∑ k : Fin 3, A (basis j) k • basis k := by
    ext k
    simp [basis, Finset.sum_apply, Pi.single_apply]
  have heval : fderiv ℝ w x (A (basis j)) i =
      ∑ k : Fin 3, A (basis j) k * coordinateDerivative k (fun p => w p i) x := by
    conv_lhs => rw [hdecompose]
    simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, ← hcomp]
  rw [coordinateDerivative, hproj.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, smul_eq_mul, P, ContinuousLinearMap.proj_apply]
  rw [heval]
  ring

theorem gradientSquared_affineVelocity_le {w : Space → Space} (hw : Differentiable ℝ w)
    (scale : ℝ) (center : Space) (A : Space ≃L[ℝ] Space) (y : Space) :
    gradientSquared (affineVelocity scale center A w) y ≤
      scale⁻¹ ^ 4 * affineGradientBound A * gradientSquared w (affinePosition scale center A y) := by
  let D (i k : Fin 3) := coordinateDerivative k (fun x => w x i) (affinePosition scale center A y)
  have hCS (i j : Fin 3) : (∑ k : Fin 3, A (basis j) k * D i k) ^ 2 ≤
      squaredSpeed (A (basis j)) * ∑ k : Fin 3, D i k ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A (basis j)) (D i)
  have hpow : (scale⁻¹ ^ 2) ^ 2 = scale⁻¹ ^ 4 := by ring
  calc
    _ = scale⁻¹ ^ 4 * ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, A (basis j) k * D i k) ^ 2 := by
      rw [gradientSquared]
      simp_rw [affineVelocity_partial hw, mul_pow, hpow]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ ≤ scale⁻¹ ^ 4 * ∑ i : Fin 3, ∑ j : Fin 3, squaredSpeed (A (basis j)) * ∑ k : Fin 3, D i k ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hCS i j)
        (by positivity)
    _ = scale⁻¹ ^ 4 * ∑ i : Fin 3, affineGradientBound A * ∑ k : Fin 3, D i k ^ 2 := by
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [affineGradientBound, Finset.sum_mul]
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]; rfl

private theorem affinePosition_inverse (scale : ℝ) (hscale : scale ≠ 0)
    (center : Space) (A : Space ≃L[ℝ] Space) :
    Function.LeftInverse (fun x => scale • A.symm (x - center)) (affinePosition scale center A) := by
  intro y
  simp [affinePosition, smul_smul, hscale]

private theorem affinePosition_right_inverse (scale : ℝ) (hscale : scale ≠ 0)
    (center : Space) (A : Space ≃L[ℝ] Space) :
    Function.RightInverse (fun x => scale • A.symm (x - center)) (affinePosition scale center A) := by
  intro x
  simp [affinePosition, smul_smul, hscale]

/-- The determinant-one affine chart scales three-dimensional volume by the cube of the frequency. -/
theorem affinePosition_map_volume {scale : ℝ} (hscale : 0 < scale)
    (center : Space) (A : Space ≃L[ℝ] Space) (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1) :
    Measure.map (affinePosition scale center A) volume = ENNReal.ofReal (scale ^ 3) • volume := by
  let L := scale⁻¹ • A.toContinuousLinearMap
  have hdet : LinearMap.det L.toLinearMap = scale⁻¹ ^ 3 := by
    change LinearMap.det (scale⁻¹ • A.toLinearEquiv.toLinearMap) = _
    rw [LinearMap.det_smul, Module.finrank_pi, Fintype.card_fin, hA, mul_one]
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi
    (f := L.toLinearMap) (hdet.trans_ne (by positivity))
  rw [hdet, ← inv_pow, inv_inv, abs_of_pos (pow_pos hscale _)] at hmap
  change Measure.map ((fun x : Space => x + center) ∘ L) volume = _
  have hm : Measurable (fun x : Space => x + center) := measurable_id.add measurable_const
  rw [← Measure.map_map hm L.continuous.measurable, show Measure.map L volume = _ from hmap, Measure.map_smul,
    (measurePreserving_add_right (volume : Measure Space) center).map_eq]

theorem setIntegral_affinePosition_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {scale : ℝ} (hscale : 0 < scale) (center : Space)
    (A : Space ≃L[ℝ] Space) (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    {f : Space → E} (hf : Continuous f) {s : Set Space} (hs : MeasurableSet s) :
    (∫ y in affinePosition scale center A ⁻¹' s, f (affinePosition scale center A y)) =
      scale ^ 3 • (∫ x in s, f x) := by
  have hcont : Continuous (affinePosition scale center A) :=
    (continuous_const.smul A.continuous).add continuous_const
  have h := setIntegral_map (μ := volume) hs hf.aestronglyMeasurable hcont.measurable.aemeasurable
  rw [affinePosition_map_volume hscale center A hA, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hscale.le _)] at h
  exact h.symm

theorem setIntegral_affinePosition {scale : ℝ} (hscale : 0 < scale) (center : Space)
    (A : Space ≃L[ℝ] Space) (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    {f : Space → ℝ} (hf : Continuous f) {s : Set Space} (hs : MeasurableSet s) :
    (∫ y in affinePosition scale center A ⁻¹' s, f (affinePosition scale center A y)) =
      scale ^ 3 * ∫ x in s, f x :=
  setIntegral_affinePosition_smul hscale center A hA hf hs

private theorem isCompact_affinePosition_preimage {scale : ℝ} (hscale : scale ≠ 0)
    (center : Space) (A : Space ≃L[ℝ] Space) {B : Set Space} (hB : IsCompact B) :
    IsCompact (affinePosition scale center A ⁻¹' B) := by
  let inv (x : Space) := scale • A.symm (x - center)
  have hEq : affinePosition scale center A ⁻¹' B = inv '' B := by
    ext y
    constructor
    · intro hy
      exact ⟨affinePosition scale center A y, hy, affinePosition_inverse scale hscale center A y⟩
    · rintro ⟨x, hx, rfl⟩
      change affinePosition scale center A (inv x) ∈ B
      rw [affinePosition_right_inverse scale hscale center A x]
      exact hx
  rw [hEq]
  exact hB.image
    (continuous_const.smul (A.symm.continuous.comp (continuous_id.sub continuous_const)))

private theorem affineGradientIntegral_le_on {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    {scale : ℝ} (hscale : 0 < scale) (center : Space) (A : Space ≃L[ℝ] Space)
    (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1) {B : Set Space} (hB : IsCompact B) :
    (∫ y in affinePosition scale center A ⁻¹' B, gradientSquared (affineVelocity scale center A w) y) ≤
      (affineGradientBound A * scale⁻¹) * ∫ x in B, gradientSquared w x := by
  let s := affinePosition scale center A ⁻¹' B
  have hs : IsCompact s := isCompact_affinePosition_preimage hscale.ne' center A hB
  have hgrad {v : Space → Space} (hv : ContDiff ℝ ∞ v) : Continuous (gradientSquared v) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (smooth_coordinateDerivative (smooth_velocity_component hv i) j).continuous.pow 2
  have hpos : Continuous (affinePosition scale center A) :=
    (continuous_const.smul A.continuous).add continuous_const
  let K := scale⁻¹ ^ 4 * affineGradientBound A
  calc
    _ ≤ ∫ y in s, K * gradientSquared w (affinePosition scale center A y) :=
      setIntegral_mono_on ((hgrad (smooth_affineVelocity hw scale center A)).continuousOn.integrableOn_compact hs)
        ((continuous_const.mul ((hgrad hw).comp hpos)).continuousOn.integrableOn_compact hs)
        hs.measurableSet (fun y _ => gradientSquared_affineVelocity_le (hw.differentiable (by simp)) scale center A y)
    _ = K * (∫ y in s, gradientSquared w (affinePosition scale center A y)) :=
      integral_const_mul (μ := volume.restrict s) K (fun y => gradientSquared w (affinePosition scale center A y))
    _ = K * (scale ^ 3 * ∫ x in B, gradientSquared w x) :=
      congrArg (fun m : ℝ => K * m) (setIntegral_affinePosition hscale center A hA (hgrad hw) hB.measurableSet)
    _ = _ := by dsimp [K]; field_simp [hscale.ne']

theorem affineGradientIntegral_le {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    {scale : ℝ} (hscale : 0 < scale) (center a : Space) (A : Space ≃L[ℝ] Space)
    (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1) :
    (∫ y in affinePosition scale center A ⁻¹' periodicCell a, gradientSquared (affineVelocity scale center A w) y) ≤
      (affineGradientBound A * scale⁻¹) * cellIntegral a (gradientSquared w) :=
  affineGradientIntegral_le_on hw hscale center A hA (B := periodicCell a) isCompact_Icc

theorem affineGradientIntegral_ge {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    {scale C : ℝ} (hscale : 0 < scale) (center a : Space) (A : Space ≃L[ℝ] Space)
    (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (hC : 0 < C)
    (hbound : affineGradientBound A.symm ≤ C) :
    (C⁻¹ * scale⁻¹) * cellIntegral a (gradientSquared w) ≤
      ∫ y in affinePosition scale center A ⁻¹' periodicCell a,
        gradientSquared (affineVelocity scale center A w) y := by
  let B := affinePosition scale center A ⁻¹' periodicCell a
  let V := affineVelocity scale center A w
  let center' := -(scale • A.symm center)
  have hdet : LinearMap.det A.symm.toLinearEquiv.toLinearMap = 1 := by
    change LinearMap.det (A.toLinearEquiv.symm : Space →ₗ[ℝ] Space) = 1
    rw [LinearEquiv.det_coe_symm, hA, inv_one]
  have hpos (x : Space) : affinePosition scale⁻¹ center' A.symm x = scale • A.symm (x - center) := by
    simp only [affinePosition, inv_inv, center', map_sub, smul_sub]
    exact (sub_eq_add_neg _ _).symm
  have hcomp (x : Space) : affinePosition scale center A (affinePosition scale⁻¹ center' A.symm x) = x := by
    rw [hpos]
    exact affinePosition_right_inverse scale hscale.ne' center A x
  have hpre : affinePosition scale⁻¹ center' A.symm ⁻¹' B = periodicCell a := by
    ext x
    change affinePosition scale center A (affinePosition scale⁻¹ center' A.symm x) ∈ periodicCell a ↔ _
    rw [hcomp]
  have hV : affineVelocity scale⁻¹ center' A.symm V = w := by
    funext x
    simp only [V, affineVelocity, inv_inv, hcomp, smul_smul, mul_inv_cancel₀ hscale.ne', one_smul]
  have hb := affineGradientIntegral_le_on (smooth_affineVelocity hw scale center A) (inv_pos.mpr hscale)
    center' A.symm hdet (isCompact_affinePosition_preimage hscale.ne' center A (B := periodicCell a) isCompact_Icc)
  change (∫ x in affinePosition scale⁻¹ center' A.symm ⁻¹' B, gradientSquared (affineVelocity scale⁻¹ center' A.symm V) x) ≤
    (affineGradientBound A.symm * (scale⁻¹)⁻¹) * ∫ y in B, gradientSquared V y at hb
  rw [hpre, hV, inv_inv] at hb
  have hphys : cellIntegral a (gradientSquared w) ≤ (C * scale) * (∫ y in B, gradientSquared V y) :=
    hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hscale.le)
      (integral_nonneg (gradientSquared_nonneg V)))
  calc
    _ = cellIntegral a (gradientSquared w) / (C * scale) := by
      simp [div_eq_mul_inv, mul_comm, mul_assoc]
    _ ≤ _ := (div_le_iff₀ (mul_pos hC hscale)).mpr (hphys.trans_eq (mul_comm _ _))

noncomputable def normalizedTime (scale origin t : ℝ) : ℝ := scale ^ 2 * (t - origin)

noncomputable def physicalTime (scale origin τ : ℝ) : ℝ := scale⁻¹ ^ 2 * τ + origin

theorem physicalTime_normalizedTime {scale : ℝ} (hscale : scale ≠ 0) (origin t : ℝ) :
    physicalTime scale origin (normalizedTime scale origin t) = t := by
  unfold physicalTime normalizedTime
  field_simp [hscale]
  ring

theorem normalizedTime_monotone (scale origin : ℝ) : Monotone (normalizedTime scale origin) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (sub_le_sub_right h origin) (sq_nonneg scale)

theorem physicalTime_monotone (scale origin : ℝ) : Monotone (physicalTime scale origin) :=
  fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left h (sq_nonneg scale⁻¹)) le_rfl

theorem physicalTime_mem_Ico {T scale origin r s τ : ℝ} (hscale : scale ≠ 0) (hr : 0 ≤ r) (hs : s < T)
    (hτ : τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s)) :
    physicalTime scale origin τ ∈ Ico 0 T := by
  have h₀ := (physicalTime_normalizedTime hscale origin r).symm.trans_le (physicalTime_monotone scale origin hτ.1)
  have h₁ := (physicalTime_monotone scale origin hτ.2).trans_eq (physicalTime_normalizedTime hscale origin s)
  exact ⟨hr.trans h₀, h₁.trans_lt hs⟩

noncomputable def normalizedGradientIntegral (scale origin : ℝ) (a : Space)
    (center : ℝ → Space) (A : ℝ → Space ≃L[ℝ] Space) (u : Velocity) (τ : ℝ) : ℝ :=
  ∫ y in affinePosition scale (center τ) (A τ) ⁻¹' periodicCell a,
    gradientSquared (affineVelocity scale (center τ) (A τ) (fun x => u (x, physicalTime scale origin τ))) y

/-- The exact normalized gradient energy, written as an integral on the physical cell. -/
theorem normalizedGradientIntegral_eq {T scale origin τ : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hscale : 0 < scale)
    (ht : physicalTime scale origin τ ∈ Ico 0 T) (a : Space)
    (center : ℝ → Space) (A : ℝ → Space ≃L[ℝ] Space)
    (hA : LinearMap.det (A τ).toLinearEquiv.toLinearMap = 1) :
    normalizedGradientIntegral scale origin a center A u τ = scale⁻¹ * cellIntegral a (fun x =>
      ∑ i : Fin 3, ∑ j : Fin 3,
        (∑ k : Fin 3, A τ (basis j) k * spacePartial k u (x, physicalTime scale origin τ) (before T) i) ^ 2) := by
  let t := physicalTime scale origin τ
  let w (x : Space) := u (x, t)
  let f (x : Space) := ∑ i : Fin 3, ∑ j : Fin 3,
    (∑ k : Fin 3, A τ (basis j) k * coordinateDerivative k (fun y => w y i) x) ^ 2
  have hw : ContDiff ℝ ∞ w := smooth_space_slice hu ht
  have hf : Continuous f := continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (continuous_finset_sum _ fun k _ => continuous_const.mul
      (smooth_coordinateDerivative (smooth_velocity_component hw i) k).continuous).pow 2
  let P := affinePosition scale (center τ) (A τ)
  let S := P ⁻¹' periodicCell a
  have hpoint (y : Space) : gradientSquared (affineVelocity scale (center τ) (A τ) w) y = scale⁻¹ ^ 4 * f (P y) := by
    have hpow : (scale⁻¹ ^ 2) ^ 2 = scale⁻¹ ^ 4 := by ring
    unfold gradientSquared f
    simp_rw [affineVelocity_partial (w := w) (hw.differentiable (by simp)), mul_pow, hpow]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  calc
    _ = ∫ y in S, scale⁻¹ ^ 4 * f (P y) := by
      change (∫ y in S, gradientSquared (affineVelocity scale (center τ) (A τ) w) y) = _
      simp_rw [hpoint]
    _ = scale⁻¹ ^ 4 * (∫ y in S, f (P y)) := integral_const_mul (μ := volume.restrict S) _ _
    _ = scale⁻¹ ^ 4 * (scale ^ 3 * cellIntegral a f) :=
      congrArg (fun z : ℝ => scale⁻¹ ^ 4 * z) (setIntegral_affinePosition (s := periodicCell a)
        hscale (center τ) (A τ) hA hf measurableSet_Icc)
    _ = scale⁻¹ * cellIntegral a f := by field_simp [hscale.ne']
    _ = _ := by
      simp only [f, w, t, coordinateDerivative_vector_slice (hu.differentiableOn (by simp)) ht]

theorem normalizedGradientIntegral_integrableOn {T scale origin r s : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hs : s < T) (a : Space) (center : ℝ → Space) (A : ℝ → Space ≃L[ℝ] Space)
    (hdet : ∀ τ, LinearMap.det (A τ).toLinearEquiv.toLinearMap = 1)
    (hA : ∀ j k : Fin 3, ContinuousOn (fun τ => A τ (basis j) k)
      (Icc (normalizedTime scale origin r) (normalizedTime scale origin s))) :
    IntegrableOn (normalizedGradientIntegral scale origin a center A u)
      (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)) := by
  let J := Icc (normalizedTime scale origin r) (normalizedTime scale origin s)
  let box := periodicCell a ×ˢ J
  let P (z : Spacetime) : Spacetime := (z.1, physicalTime scale origin z.2)
  let f (z : Spacetime) := ∑ i : Fin 3, ∑ j : Fin 3,
    (∑ k : Fin 3, A z.2 (basis j) k * spacePartial k u (P z) (before T) i) ^ 2
  have hP : Continuous P := continuous_fst.prodMk ((continuous_const.mul continuous_snd).add continuous_const)
  have hSub : MapsTo P box (before T) := fun z hz =>
    (mem_before (P z) T).mpr (physicalTime_mem_Ico hscale.ne' hr hs hz.2)
  have hbLin (j k : Fin 3) : ContinuousOn (fun z : Spacetime => A z.2 (basis j) k) box :=
    (hA j k).comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hbDeriv (k i : Fin 3) : ContinuousOn (fun z => spacePartial k u (P z) (before T) i) box :=
    ((continuous_apply i).comp_continuousOn (smooth_spacePartial_before hu k).continuousOn).comp
      hP.continuousOn hSub
  have hf : ContinuousOn f box := continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
    (continuousOn_finset_sum _ fun k _ => (hbLin j k).mul (hbDeriv k i)).pow 2
  have hI : IntegrableOn f box := hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
  have hF : IntegrableOn (fun τ => scale⁻¹ * cellIntegral a (fun x => f (x, τ))) J :=
    hI.integral_prod_right.const_mul _
  have hF' := hF.mono_set (show Ioc (normalizedTime scale origin r) (normalizedTime scale origin s) ⊆ J from
    Ioc_subset_Icc_self)
  apply hF'.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := normalizedTime scale origin r)
    (b := normalizedTime scale origin s))] with τ hτ
  exact (normalizedGradientIntegral_eq hu hscale (physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ))
    a center A (hdet τ)).symm

private theorem intervalIntegral_physicalTime {scale : ℝ} (hscale : scale ≠ 0)
    (origin r s : ℝ) (f : ℝ → ℝ) :
    (∫ τ in normalizedTime scale origin r..normalizedTime scale origin s, f (physicalTime scale origin τ)) =
      scale ^ 2 * (∫ t in r..s, f t) := by
  have h := intervalIntegral.integral_comp_mul_add
    (a := normalizedTime scale origin r) (b := normalizedTime scale origin s)
    (c := scale⁻¹ ^ 2) f (pow_ne_zero _ (inv_ne_zero hscale)) origin
  change (∫ τ in normalizedTime scale origin r..normalizedTime scale origin s, f (physicalTime scale origin τ)) =
    (scale⁻¹ ^ 2)⁻¹ • (∫ t in physicalTime scale origin (normalizedTime scale origin r)..
      physicalTime scale origin (normalizedTime scale origin s), f t) at h
  rwa [physicalTime_normalizedTime hscale, physicalTime_normalizedTime hscale, inv_pow, inv_inv, smul_eq_mul] at h

/-- Integrating along the parabolic clock multiplies a physical time
    integral by the square of the normalization frequency. -/
theorem intervalIntegral_comp_physicalTime {scale : ℝ} (hscale : scale ≠ 0)
    (origin r s : ℝ) (f : ℝ → ℝ) :
    (∫ τ in normalizedTime scale origin r..normalizedTime scale origin s, f (physicalTime scale origin τ)) =
      scale ^ 2 * (∫ t in r..s, f t) :=
  intervalIntegral_physicalTime hscale origin r s f

private theorem intervalIntegrable_physicalTime {scale origin r s : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume r s) :
    IntervalIntegrable (fun τ => f (physicalTime scale origin τ)) volume
      (normalizedTime scale origin r) (normalizedTime scale origin s) := by
  have h := (hf.comp_add_right origin).comp_mul_left (c := scale⁻¹ ^ 2)
  simpa only [physicalTime, normalizedTime, inv_pow, div_inv_eq_mul, mul_comm (scale ^ 2)] using h

private theorem intervalIntegrable_dissipationDensity {T ν r s : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space) :
    IntervalIntegrable (dissipationDensity T ν a u) volume r s :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr
    ((dissipationDensity_integrableOn hu hs a).mono_set (fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩))

private theorem intervalIntegral_unit_dissipation {T ν r s : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (a : Space) : (∫ t in r..s, dissipationDensity T 1 a u t) =
      (dissipationMeasure T ν a u (Ioc r s)).toReal / ν := by
  have hνF : dissipationDensity T ν a u = fun t => ν * dissipationDensity T 1 a u t := by
    funext t
    simp [dissipationDensity]
  rw [dissipationMeasure_Ioc hu hν.le hr hrs hs, hνF, intervalIntegral.integral_const_mul,
    mul_div_cancel_left₀ _ hν.ne']

/-- An upper bound for the normalized dissipation with a possibly time-dependent affine chart.
    The spatial integrals use the full normalized image of the physical period cell. -/
theorem normalizedDissipation_le {T ν scale origin r s C : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hν : 0 < ν) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space)
    (center : ℝ → Space) (A : ℝ → Space ≃L[ℝ] Space)
    (hdet : ∀ τ, LinearMap.det (A τ).toLinearEquiv.toLinearMap = 1)
    (hC : ∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
      affineGradientBound (A τ) ≤ C)
    (hD : IntegrableOn (normalizedGradientIntegral scale origin a center A u)
      (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))) :
    (∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
        normalizedGradientIntegral scale origin a center A u τ) ≤
      C * scale * ((dissipationMeasure T ν a u (Ioc r s)).toReal / ν) := by
  let D := normalizedGradientIntegral scale origin a center A u
  let F := dissipationDensity T 1 a u
  let R := normalizedTime scale origin r
  let S := normalizedTime scale origin s
  have hRS : R ≤ S := normalizedTime_monotone scale origin hrs
  have hF : IntervalIntegrable F volume r s := intervalIntegrable_dissipationDensity hu hr hrs hs a
  have hnorm : IntervalIntegrable (fun τ => F (physicalTime scale origin τ)) volume R S :=
    intervalIntegrable_physicalTime hF
  have hpoint (τ : ℝ) (hτ : τ ∈ Icc R S) : D τ ≤ C * scale⁻¹ * F (physicalTime scale origin τ) := by
    let t := physicalTime scale origin τ
    have ht : t ∈ Ico 0 T := physicalTime_mem_Ico hscale.ne' hr hs hτ
    have hcell := dissipationDensity_slice (ν := (1 : ℝ)) (hu.differentiableOn (by simp)) ht a
    rw [one_mul] at hcell
    calc
      _ ≤ affineGradientBound (A τ) * scale⁻¹ * cellIntegral a (gradientSquared (fun x => u (x, t))) :=
        affineGradientIntegral_le (smooth_space_slice hu ht) hscale (center τ) a (A τ) (hdet τ)
      _ = affineGradientBound (A τ) * scale⁻¹ * F t := by rw [← hcell]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC τ hτ) (inv_nonneg.mpr hscale.le))
        (dissipationDensity_nonneg zero_le_one T a u t)
  have hphys : (∫ t in r..s, F t) = (dissipationMeasure T ν a u (Ioc r s)).toReal / ν :=
    intervalIntegral_unit_dissipation hu hν hr hrs hs a
  calc
    _ = ∫ τ in R..S, D τ := (intervalIntegral.integral_of_le hRS).symm
    _ ≤ ∫ τ in R..S, (C * scale⁻¹) * F (physicalTime scale origin τ) :=
      intervalIntegral.integral_mono_on hRS ((intervalIntegrable_iff_integrableOn_Ioc_of_le hRS).mpr hD)
        (hnorm.const_mul (C * scale⁻¹)) hpoint
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_physicalTime hscale.ne', hphys]
      field_simp [hscale.ne']

/-- A bound on the inverse affine chart gives the lower half of the dissipation comparison. -/
theorem le_normalizedDissipation {T ν scale origin r s C : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hν : 0 < ν) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space)
    (center : ℝ → Space) (A : ℝ → Space ≃L[ℝ] Space) (hC : 0 < C)
    (hdet : ∀ τ, LinearMap.det (A τ).toLinearEquiv.toLinearMap = 1)
    (hbound : ∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
      affineGradientBound (A τ).symm ≤ C)
    (hD : IntegrableOn (normalizedGradientIntegral scale origin a center A u)
      (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))) :
    C⁻¹ * scale * ((dissipationMeasure T ν a u (Ioc r s)).toReal / ν) ≤
      ∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
        normalizedGradientIntegral scale origin a center A u τ := by
  let D := normalizedGradientIntegral scale origin a center A u
  let F := dissipationDensity T 1 a u
  let R := normalizedTime scale origin r
  let S := normalizedTime scale origin s
  have hRS : R ≤ S := normalizedTime_monotone scale origin hrs
  have hF : IntervalIntegrable F volume r s := intervalIntegrable_dissipationDensity hu hr hrs hs a
  have hnorm : IntervalIntegrable (fun τ => F (physicalTime scale origin τ)) volume R S :=
    intervalIntegrable_physicalTime hF
  have hpoint (τ : ℝ) (hτ : τ ∈ Icc R S) : (C⁻¹ * scale⁻¹) * F (physicalTime scale origin τ) ≤ D τ := by
    have ht : physicalTime scale origin τ ∈ Ico 0 T := physicalTime_mem_Ico hscale.ne' hr hs hτ
    dsimp [F, D, normalizedGradientIntegral]
    rw [dissipationDensity_slice (hu.differentiableOn (by simp)) ht, one_mul]
    exact affineGradientIntegral_ge (smooth_space_slice hu ht) hscale (center τ) a (A τ) (hdet τ) hC (hbound τ hτ)
  have hphys : (∫ t in r..s, F t) = (dissipationMeasure T ν a u (Ioc r s)).toReal / ν :=
    intervalIntegral_unit_dissipation hu hν hr hrs hs a
  calc
    _ = ∫ τ in R..S, (C⁻¹ * scale⁻¹) * F (physicalTime scale origin τ) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_physicalTime hscale.ne', hphys]
      field_simp [hscale.ne']
    _ ≤ ∫ τ in R..S, D τ := intervalIntegral.integral_mono_on hRS
      (hnorm.const_mul (C⁻¹ * scale⁻¹)) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hRS).mpr hD) hpoint
    _ = _ := intervalIntegral.integral_of_le hRS

theorem gradientSquared_affineVelocity_refl {w : Space → Space} (hw : Differentiable ℝ w)
    (scale : ℝ) (center y : Space) :
    gradientSquared (affineVelocity scale center (ContinuousLinearEquiv.refl ℝ Space) w) y =
      scale⁻¹ ^ 4 * gradientSquared w (affinePosition scale center (ContinuousLinearEquiv.refl ℝ Space) y) := by
  let x := affinePosition scale center (ContinuousLinearEquiv.refl ℝ Space) y
  have hpartial (i j : Fin 3) : coordinateDerivative j
      (fun z => affineVelocity scale center (ContinuousLinearEquiv.refl ℝ Space) w z i) y =
        scale⁻¹ ^ 2 * coordinateDerivative j (fun z => w z i) x := by
    rw [affineVelocity_partial hw]
    congr 1
    change (∑ k : Fin 3, basis j k * coordinateDerivative k (fun z => w z i) x) = _
    rw [Finset.sum_eq_single j]
    · simp [basis]
    · intro k _ hk
      simp [basis, hk]
    · simp
  unfold gradientSquared
  have hpow : (scale⁻¹ ^ 2) ^ 2 = scale⁻¹ ^ 4 := by ring
  simp_rw [hpartial, mul_pow, hpow]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

theorem affineGradientIntegral_refl {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    {scale : ℝ} (hscale : 0 < scale) (center a : Space) :
    (∫ y in affinePosition scale center (ContinuousLinearEquiv.refl ℝ Space) ⁻¹' periodicCell a,
      gradientSquared (affineVelocity scale center (ContinuousLinearEquiv.refl ℝ Space) w) y) =
      scale⁻¹ * cellIntegral a (gradientSquared w) := by
  let A := ContinuousLinearEquiv.refl ℝ Space
  let s := affinePosition scale center A ⁻¹' periodicCell a
  have hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1 := by
    change LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space) = 1
    exact LinearMap.det_id
  have hcont : Continuous (gradientSquared w) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (smooth_coordinateDerivative (smooth_velocity_component hw i) j).continuous.pow 2
  simp_rw [gradientSquared_affineVelocity_refl (hw.differentiable (by simp))]
  calc
    _ = scale⁻¹ ^ 4 * (∫ y in s, gradientSquared w (affinePosition scale center A y)) :=
      integral_const_mul (μ := volume.restrict s) _ _
    _ = scale⁻¹ ^ 4 * (scale ^ 3 * cellIntegral a (gradientSquared w)) :=
      congrArg (fun z : ℝ => scale⁻¹ ^ 4 * z)
        (setIntegral_affinePosition (s := periodicCell a) hscale center A hA hcont measurableSet_Icc)
    _ = _ := by field_simp [hscale.ne']

theorem normalizedGradientIntegral_refl_eq {T scale origin τ : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hscale : 0 < scale)
    (hτ : physicalTime scale origin τ ∈ Ico 0 T) (a : Space) (center : ℝ → Space) :
    normalizedGradientIntegral scale origin a center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u τ =
      scale⁻¹ * dissipationDensity T 1 a u (physicalTime scale origin τ) := by
  unfold normalizedGradientIntegral
  rw [affineGradientIntegral_refl (smooth_space_slice hu hτ) hscale,
    dissipationDensity_slice (hu.differentiableOn (by simp)) hτ, one_mul]

theorem normalizedGradientIntegral_integrableOn_refl {T scale origin r s : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space) (center : ℝ → Space) :
    IntegrableOn (normalizedGradientIntegral scale origin a center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u)
      (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)) := by
  have hRS := normalizedTime_monotone scale origin hrs
  have hF : IntervalIntegrable (dissipationDensity T 1 a u) volume r s :=
    intervalIntegrable_dissipationDensity hu hr hrs hs a
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hRS).mp
    ((intervalIntegrable_physicalTime hF).const_mul scale⁻¹)
  apply hI.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := normalizedTime scale origin r)
    (b := normalizedTime scale origin s))] with τ hτ
  exact (normalizedGradientIntegral_refl_eq hu hscale
    (physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)) a center).symm

theorem normalizedDissipation_integral_eq_refl {T ν scale origin r s : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hν : 0 < ν) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space) (center : ℝ → Space) :
    (∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
      normalizedGradientIntegral scale origin a center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u τ) =
      scale * ((dissipationMeasure T ν a u (Ioc r s)).toReal / ν) := by
  have hRS := normalizedTime_monotone scale origin hrs
  rw [← intervalIntegral.integral_of_le hRS]
  calc
    _ = ∫ τ in normalizedTime scale origin r..normalizedTime scale origin s,
        scale⁻¹ * dissipationDensity T 1 a u (physicalTime scale origin τ) := by
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [uIcc_of_le hRS] at hτ
      exact normalizedGradientIntegral_refl_eq hu hscale (physicalTime_mem_Ico hscale.ne' hr hs hτ) a center
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_physicalTime hscale.ne',
        intervalIntegral_unit_dissipation hu hν hr hrs hs a]
      field_simp [hscale.ne']

/-- The isotropic normalization preserves the time integral of the square of the
    unweighted dissipation density. -/
theorem normalizedDissipation_sq_integral_eq {T scale origin r s : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space) (center : ℝ → Space) :
    (∫ τ in normalizedTime scale origin r..normalizedTime scale origin s,
      (normalizedGradientIntegral scale origin a center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u τ) ^ 2) =
      ∫ t in r..s, (dissipationDensity T 1 a u t) ^ 2 := by
  let D := normalizedGradientIntegral scale origin a center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  let F (t : ℝ) := (dissipationDensity T 1 a u t) ^ 2
  let R := normalizedTime scale origin r
  let S := normalizedTime scale origin s
  have hRS : R ≤ S := normalizedTime_monotone scale origin hrs
  have hpoint : EqOn (fun τ => (D τ) ^ 2)
      (fun τ => scale⁻¹ ^ 2 * F (physicalTime scale origin τ)) (uIcc R S) := by
    intro τ hτ
    rw [uIcc_of_le hRS] at hτ
    let t := physicalTime scale origin τ
    have ht : t ∈ Ico 0 T := physicalTime_mem_Ico hscale.ne' hr hs hτ
    change (D τ) ^ 2 = scale⁻¹ ^ 2 * F t
    unfold D F
    rw [normalizedGradientIntegral_refl_eq hu hscale ht a center, mul_pow]
  calc
    _ = ∫ τ in R..S, scale⁻¹ ^ 2 * F (physicalTime scale origin τ) := intervalIntegral.integral_congr hpoint
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_physicalTime hscale.ne']
      field_simp [hscale.ne']
      rfl

end NavierStokes
