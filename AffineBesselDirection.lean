import AffineBesselMomentum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Directional derivatives in Fourier Sobolev coordinates

The negative-order coordinate of a derivative is the divergence of a
flux with direction (d). Its negative real adjoint recovers the
physical derivative from a positive-order coordinate.
-/

open MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "L²" F:max => Lp F 2 vol
local notation "D" => LineDeriv.lineDerivOp
private noncomputable abbrev b := EuclideanSpace.basisFun (Fin 3) ℝ

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [IsScalarTower ℝ ℂ F]

private theorem norm_direction_coordinate_le (d : V) (i : Fin 3) : ‖d i‖ ≤ ‖d‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖d j‖) (Finset.mem_univ i)

private noncomputable def directionalFluxSlots (d : V) : L² F →L[ℝ] (Fin 3 → L² F) :=
  ContinuousLinearMap.pi fun i => (d i) • ContinuousLinearMap.id ℝ (L² F)

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
private theorem directionalFluxSlots_apply (d : V) (q : L² F) (i : Fin 3) :
    directionalFluxSlots d q i = (d i) • q := rfl

/-- A directional derivative as the negative Sobolev coordinate of a
    distributional divergence. -/
noncomputable def besselDirectionalFlux (σ : ℝ) (hσ : 1 ≤ σ) (d : V) : L² F →L[ℝ] L² F :=
  (besselFluxDivergence σ hσ).comp (directionalFluxSlots d)

theorem norm_besselDirectionalFlux_le (σ : ℝ) (hσ : 1 ≤ σ) (d : V) :
    ‖besselDirectionalFlux (F := F) σ hσ d‖ ≤ (3 * (2 * Real.pi)) * ‖d‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  have hslot : ‖directionalFluxSlots d q‖ ≤ ‖d‖ * ‖q‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [directionalFluxSlots_apply, norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_direction_coordinate_le d i) (norm_nonneg q)
  change ‖besselFluxDivergence σ hσ (directionalFluxSlots d q)‖ ≤ _
  rw [mul_assoc]
  exact (norm_besselFluxDivergence_le σ hσ (directionalFluxSlots d q)).trans
    (mul_le_mul_of_nonneg_left hslot (by positivity))

theorem continuous_besselDirectionalFlux_apply {X : Type*} [TopologicalSpace X]
    (σ : ℝ) (hσ : 1 ≤ σ) {d : X → V} {q : X → L² F} (hd : Continuous d) (hq : Continuous q) :
    Continuous (fun x => besselDirectionalFlux σ hσ (d x) (q x)) := by
  apply (besselFluxDivergence σ hσ).continuous.comp
  apply continuous_pi
  intro i
  change Continuous (fun x => (d x i) • q x)
  exact ((EuclideanSpace.proj i).continuous.comp hd).smul hq

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
private theorem toLp_directional_eq_sum (d : V) (φ : 𝓢(V, F)) :
    (D d φ).toLp 2 vol = ∑ i : Fin 3, (d i) • (D (b i) φ).toLp 2 vol := by
  have hd : (∑ i : Fin 3, (d i) • b i) = d := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr d
  have h : D d φ = ∑ i : Fin 3, (d i) • D (b i) φ := by
    ext x
    simp only [SchwartzMap.sum_apply, SchwartzMap.smul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    conv_lhs => rw [← hd]
    simp only [map_sum, map_smul]
  let T := SchwartzMap.toLpCLM ℝ F 2 vol
  change T (D d φ) = ∑ i : Fin 3, (d i) • T (D (b i) φ)
  rw [h, map_sum]
  simp only [map_smul]

/-- The weak directional flux agrees with the derivative of a Schwartz
    field in the negative Fourier Sobolev coordinate. -/
theorem besselDirectionalFlux_schwartz {σ : ℝ} (hσ : 1 ≤ σ) (d : V) (f : 𝓢(V, F)) :
    besselDirectionalFlux σ hσ d (f.toLp 2 vol) =
      negativeBesselSnapshot σ (zero_le_one.trans hσ) ((D d f).toLp 2 vol) := by
  let T := SchwartzMap.toLpCLM ℝ F 2 vol
  have hslot : directionalFluxSlots d (f.toLp 2 vol) =
      fun i : Fin 3 => (((d i) • f : 𝓢(V, F))).toLp 2 vol := by
    funext i
    change (d i) • T f = T ((d i) • f)
    exact (T.map_smul _ _).symm
  unfold besselDirectionalFlux
  rw [ContinuousLinearMap.comp_apply, hslot, besselFluxDivergence_schwartz hσ]
  change negativeBesselSnapshot σ (zero_le_one.trans hσ)
      (T (∑ i : Fin 3, D (b i) ((d i) • f))) =
    negativeBesselSnapshot σ (zero_le_one.trans hσ) ((D d f).toLp 2 vol)
  apply congrArg (negativeBesselSnapshot σ (zero_le_one.trans hσ))
  simp only [map_sum, LineDeriv.lineDerivOp_smul, map_smul]
  exact (toLp_directional_eq_sum d f).symm

/-- In physical coordinates the derivative transfers to the test with
    a minus sign. -/
theorem real_inner_besselDirectionalFlux_schwartz {σ : ℝ} (hσ : 1 ≤ σ) (d : V)
    (q : L² F) (φ : 𝓢(V, F)) {z : L² F} (hz : RepresentsFourierSobolev σ (φ.toLp 2 vol) z) :
    (⟪besselDirectionalFlux σ hσ d q, z⟫_ℂ).re = -(⟪q, (D d φ).toLp 2 vol⟫_ℂ).re := by
  have h := affineBesselTimeDerivative_schwartz hσ (directionalFluxSlots d q) 0 0 φ hz
  simp only [affineBesselTimeDerivative, map_zero, add_zero, inner_zero_left, Complex.zero_re] at h
  rw [toLp_directional_eq_sum, inner_sum, Complex.re_sum]
  change (⟪besselFluxDivergence σ hσ (directionalFluxSlots d q), z⟫_ℂ).re = _
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let w : L² F := (D (b i) φ).toLp 2 vol
  rw [directionalFluxSlots_apply]
  letI : InnerProductSpace ℝ (L² F) := InnerProductSpace.complexToReal
  change ⟪(d i) • q, w⟫_ℝ = ⟪q, (d i) • w⟫_ℝ
  exact (real_inner_smul_left q w (d i)).trans (real_inner_smul_right q w (d i)).symm

/-- Recover the physical directional derivative from a positive Fourier
    coordinate of order at least one. -/
noncomputable def physicalBesselDirectionalDerivative (σ : ℝ) (hσ : 1 ≤ σ)
    (d : V) : L² F →L[ℝ] L² F := by
  letI : InnerProductSpace ℝ (L² F) := InnerProductSpace.complexToReal
  exact -(besselDirectionalFlux σ hσ d).adjoint

theorem norm_physicalBesselDirectionalDerivative_le (σ : ℝ) (hσ : 1 ≤ σ) (d : V) :
    ‖physicalBesselDirectionalDerivative (F := F) σ hσ d‖ ≤ (3 * (2 * Real.pi)) * ‖d‖ := by
  let T : L² F →L[ℝ] L² F := besselDirectionalFlux σ hσ d
  letI : InnerProductSpace ℝ (L² F) := InnerProductSpace.complexToReal
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let w : L² F := T.adjoint z
  change ‖-w‖ ≤ _
  rw [norm_neg w]
  have h : ⟪w, w⟫_ℝ = ⟪T w, z⟫_ℝ := ContinuousLinearMap.adjoint_inner_right T w z
  have hb := norm_inner_le_norm (𝕜 := ℝ) (T w) z
  rw [← h, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)] at hb
  have hT := T.le_of_opNorm_le (norm_besselDirectionalFlux_le (F := F) σ hσ d) w
  rcases eq_or_lt_of_le (norm_nonneg w) with hw | hw
  · rw [← hw]
    positivity
  · apply le_of_mul_le_mul_right _ hw
    calc
      ‖w‖ * ‖w‖ ≤ ‖T w‖ * ‖z‖ := by simpa only [pow_two] using hb
      _ ≤ ((3 * (2 * Real.pi)) * ‖d‖) * ‖w‖ * ‖z‖ :=
        mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ = _ := by ring

theorem physicalBesselDirectionalDerivative_schwartz {σ : ℝ} (hσ : 1 ≤ σ)
    (d : V) (φ : 𝓢(V, F)) {z : L² F} (hz : RepresentsFourierSobolev σ (φ.toLp 2 vol) z) :
    physicalBesselDirectionalDerivative σ hσ d z = (D d φ).toLp 2 vol := by
  letI : InnerProductSpace ℝ (L² F) := InnerProductSpace.complexToReal
  apply ext_inner_left ℝ
  intro q
  let T : L² F →L[ℝ] L² F := besselDirectionalFlux σ hσ d
  change ⟪q, (-T.adjoint) z⟫_ℝ = _
  rw [ContinuousLinearMap.neg_apply T.adjoint z, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right T]
  change -(⟪besselDirectionalFlux σ hσ d q, z⟫_ℂ).re = (⟪q, (D d φ).toLp 2 vol⟫_ℂ).re
  rw [real_inner_besselDirectionalFlux_schwartz hσ d q φ hz, neg_neg]

private theorem physicalBesselDirectionalDerivative_eq_sum {σ : ℝ} (hσ : 1 ≤ σ)
    (d : V) (z : L² F) :
    physicalBesselDirectionalDerivative σ hσ d z =
      ∑ i : Fin 3, (d i) • physicalBesselDirectionalDerivative σ hσ (b i) z := by
  let P := physicalBesselDirectionalDerivative (F := F) σ hσ d
  let T : L² F →L[ℝ] L² F := ∑ i : Fin 3, (d i) • physicalBesselDirectionalDerivative σ hσ (b i)
  have hs : {v : L² F | ∃ f : 𝓢(V, F), RepresentsFourierSobolev σ (f.toLp 2 vol) v} ⊆
      {v : L² F | P v = T v} := by
    rintro v ⟨f, hf⟩
    change physicalBesselDirectionalDerivative σ hσ d v = T v
    rw [physicalBesselDirectionalDerivative_schwartz hσ d f hf, toLp_directional_eq_sum]
    simp only [T, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      physicalBesselDirectionalDerivative_schwartz hσ _ f hf]
  have h := closure_minimal hs (isClosed_eq P.continuous T.continuous)
    (dense_fourierSobolevCoordinates_schwartz σ z)
  simpa only [mem_setOf_eq, P, T, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply] using h

theorem continuous_physicalBesselDirectionalDerivative_apply {X : Type*} [TopologicalSpace X]
    (σ : ℝ) (hσ : 1 ≤ σ) {d : X → V} {z : X → L² F} (hd : Continuous d) (hz : Continuous z) :
    Continuous (fun x => physicalBesselDirectionalDerivative σ hσ (d x) (z x)) := by
  have he : (fun x => physicalBesselDirectionalDerivative σ hσ (d x) (z x)) =
      fun x => ∑ i : Fin 3, (d x i) • physicalBesselDirectionalDerivative σ hσ (b i) (z x) :=
    funext fun x => physicalBesselDirectionalDerivative_eq_sum hσ (d x) (z x)
  rw [he]
  apply continuous_finset_sum
  intro i _
  exact ((EuclideanSpace.proj i).continuous.comp hd).smul
    ((physicalBesselDirectionalDerivative σ hσ (b i)).continuous.comp hz)

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
private theorem norm_lowerFourierSobolev_le_one (σ : ℝ) (hσ : 0 ≤ σ) :
    ‖lowerFourierSobolev (F := F) 0 σ hσ‖ ≤ 1 := by
  unfold lowerFourierSobolev
  exact norm_pointwiseL2Operator_le _ _ _

/-- The continuous linear version of physical reconstruction from a
    nonnegative Fourier Sobolev coordinate. -/
noncomputable def physicalFourierSobolevCLM (σ : ℝ) (hσ : 0 ≤ σ) : L² F →L[ℝ] L² F :=
  ((Lp.fourierTransformₗᵢ V F).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
    (lowerFourierSobolev 0 σ hσ)

theorem physicalFourierSobolevCLM_apply (σ : ℝ) (hσ : 0 ≤ σ) (z : L² F) :
    physicalFourierSobolevCLM σ hσ z = physicalFourierSobolev σ hσ z := rfl

theorem norm_physicalFourierSobolevCLM_le_one (σ : ℝ) (hσ : 0 ≤ σ) :
    ‖physicalFourierSobolevCLM (F := F) σ hσ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  let L : L² F →L[ℝ] L² F := lowerFourierSobolev 0 σ hσ
  have hL : ‖L‖ ≤ 1 := norm_lowerFourierSobolev_le_one (F := F) σ hσ
  change ‖(Lp.fourierTransformₗᵢ V F).symm (L z)‖ ≤ 1 * ‖z‖
  rw [LinearIsometryEquiv.norm_map]
  exact L.le_of_opNorm_le hL z

/-- The continuous linear embedding of physical signals in a negative
    Fourier Sobolev coordinate. -/
noncomputable def negativeBesselSnapshotCLM (σ : ℝ) (hσ : 0 ≤ σ) : L² F →L[ℝ] L² F :=
  (lowerFourierSobolev 0 σ hσ).comp
    ((Lp.fourierTransformₗᵢ V F).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)

theorem negativeBesselSnapshotCLM_apply (σ : ℝ) (hσ : 0 ≤ σ) (u : L² F) :
    negativeBesselSnapshotCLM σ hσ u = negativeBesselSnapshot σ hσ u := rfl

theorem norm_negativeBesselSnapshotCLM_le_one (σ : ℝ) (hσ : 0 ≤ σ) :
    ‖negativeBesselSnapshotCLM (F := F) σ hσ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  let L : L² F →L[ℝ] L² F := lowerFourierSobolev 0 σ hσ
  have hL : ‖L‖ ≤ 1 := norm_lowerFourierSobolev_le_one (F := F) σ hσ
  change ‖L ((Lp.fourierTransformₗᵢ V F) u)‖ ≤ 1 * ‖u‖
  rw [← LinearIsometryEquiv.norm_map (Lp.fourierTransformₗᵢ V F) u]
  exact L.le_of_opNorm_le hL ((Lp.fourierTransformₗᵢ V F) u)

end NavierStokes
