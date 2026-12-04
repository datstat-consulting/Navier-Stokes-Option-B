import VectorBesselAntiWick
import AffineBesselLeray

/-!
# Affine diffusion and Leray projection

The diffusion symbol is scalar in the velocity components. It commutes
with the affine Leray multiplier on Fourier Sobolev coordinates.
The two projections therefore sandwich the diffusion commutator.
-/

open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp

private noncomputable abbrev direction (A : V ≃L[ℝ] V) (i : Fin 3) : V :=
  A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- The Fourier symbol of the diffusion in the inverse basis directions. -/
noncomputable def affineMetricDiffusionSymbol (A : V ≃L[ℝ] V) (ξ : V) : ℝ :=
  -((2 * Real.pi) ^ 2 * ∑ i : Fin 3, ⟪ξ, direction A i⟫_ℝ ^ 2)

/-- The symbol including the input and output Sobolev weights. -/
noncomputable def weightedAffineMetricDiffusionSymbol (σ : ℝ) (A : V ≃L[ℝ] V) (ξ : V) : ℝ :=
  annularSobolevWeight (-σ - 1) ξ * affineMetricDiffusionSymbol A ξ

private noncomputable def diffusionSymbolBound (A : V ≃L[ℝ] V) : ℝ :=
  (2 * Real.pi) ^ 2 * ∑ i : Fin 3, ‖direction A i‖ ^ 2

private theorem diffusionSymbolBound_nonneg (A : V ≃L[ℝ] V) : 0 ≤ diffusionSymbolBound A := by
  unfold diffusionSymbolBound
  positivity

private theorem annularSobolevWeight_diffusion_radial_le_one {σ : ℝ} (hσ : 1 ≤ σ) (ξ : V) :
    annularSobolevWeight (-σ - 1) ξ * ‖ξ‖ ^ 2 ≤ 1 := by
  calc
    _ ≤ annularSobolevWeight (-2) ξ * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (annularSobolevWeight_mono (by linarith) ξ) (sq_nonneg _)
    _ ≤ 1 := by
      unfold annularSobolevWeight
      rw [show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_inv_mul]
      exact (div_le_one (by positivity)).mpr (by linarith)

private theorem abs_weightedDiffusionSymbol_le {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (ξ : V) :
    |weightedAffineMetricDiffusionSymbol σ A ξ| ≤ diffusionSymbolBound A := by
  have hi (i : Fin 3) : ⟪ξ, direction A i⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖direction A i‖ ^ 2 := by
    rw [← mul_pow]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm ξ (direction A i)) 2
  have hsum :
      (∑ i : Fin 3, ⟪ξ, direction A i⟫_ℝ ^ 2) ≤ ‖ξ‖ ^ 2 * ∑ i : Fin 3, ‖direction A i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hi i
  unfold weightedAffineMetricDiffusionSymbol affineMetricDiffusionSymbol
  rw [abs_mul, abs_of_nonneg (annularSobolevWeight_pos _ _).le, abs_neg,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  calc
    _ ≤ annularSobolevWeight (-σ - 1) ξ * ((2 * Real.pi) ^ 2 *
        (‖ξ‖ ^ 2 * ∑ i : Fin 3, ‖direction A i‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
        (annularSobolevWeight_pos _ _).le
    _ = diffusionSymbolBound A * (annularSobolevWeight (-σ - 1) ξ * ‖ξ‖ ^ 2) := by
      unfold diffusionSymbolBound
      ring
    _ ≤ diffusionSymbolBound A := mul_le_of_le_one_right (diffusionSymbolBound_nonneg A)
      (annularSobolevWeight_diffusion_radial_le_one hσ ξ)

private noncomputable def diffusionCoordinateMultiplier (σ : ℝ) (A : V ≃L[ℝ] V)
    (ξ : V) : C³ →L[ℝ] C³ :=
  weightedAffineMetricDiffusionSymbol σ A ξ • ContinuousLinearMap.id ℝ C³

private theorem aestronglyMeasurable_diffusionCoordinateMultiplier (σ : ℝ) (A : V ≃L[ℝ] V) :
    AEStronglyMeasurable (diffusionCoordinateMultiplier σ A) vol := by
  have h : Continuous (affineMetricDiffusionSymbol A) := by
    unfold affineMetricDiffusionSymbol
    fun_prop
  exact (((continuous_annularSobolevWeight (-σ - 1)).mul h).smul continuous_const).aestronglyMeasurable

private theorem norm_diffusionCoordinateMultiplier_le {σ : ℝ} (hσ : 1 ≤ σ) (A : V ≃L[ℝ] V) :
    ∀ᵐ ξ ∂vol, ‖diffusionCoordinateMultiplier σ A ξ‖ ≤ diffusionSymbolBound A := by
  refine Eventually.of_forall fun ξ => ?_
  rw [diffusionCoordinateMultiplier, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (abs_weightedDiffusionSymbol_le hσ A ξ)

/-- Diffusion from the order-one Fourier coordinate to order `-σ`. -/
noncomputable def affineBesselMetricDiffusion (σ : ℝ) (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) : Packet →L[ℝ] Packet :=
  pointwiseL2Operator (diffusionCoordinateMultiplier σ A) (aestronglyMeasurable_diffusionCoordinateMultiplier σ A)
    (diffusionSymbolBound_nonneg A) (norm_diffusionCoordinateMultiplier_le hσ A)

theorem coeFn_affineBesselMetricDiffusion {σ : ℝ} (hσ : 1 ≤ σ) (A : V ≃L[ℝ] V) (z : Packet) :
    (affineBesselMetricDiffusion σ hσ A z : V → C³) =ᵐ[vol]
      fun ξ => weightedAffineMetricDiffusionSymbol σ A ξ • z ξ :=
  coeFn_pointwiseL2Operator (aestronglyMeasurable_diffusionCoordinateMultiplier σ A)
    (diffusionSymbolBound_nonneg A) (norm_diffusionCoordinateMultiplier_le hσ A) z

/-- The diffusion multiplier bound is uniform over frames with bounded
    inverse and over negative orders at least one. -/
theorem norm_affineBesselMetricDiffusion_le {σ : ℝ} (hσ : 1 ≤ σ) (A : V ≃L[ℝ] V) :
    ‖affineBesselMetricDiffusion σ hσ A‖ ≤ (2 * Real.pi) ^ 2 * (3 * ‖A.symm.toContinuousLinearMap‖ ^ 2) := by
  have h := norm_pointwiseL2Operator_le (aestronglyMeasurable_diffusionCoordinateMultiplier σ A)
    (diffusionSymbolBound_nonneg A) (norm_diffusionCoordinateMultiplier_le hσ A)
  refine h.trans ?_
  unfold diffusionSymbolBound
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ ∑ _i : Fin 3, ‖A.symm.toContinuousLinearMap‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      have hnorm := A.symm.toContinuousLinearMap.le_opNorm (EuclideanSpace.basisFun (Fin 3) ℝ i)
      simpa only [direction, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one] using hnorm
    _ = _ := by simp [nsmul_eq_mul]

private theorem abs_weightedDiffusionSymbol_sub_le {σ : ℝ} (hσ : 1 ≤ σ)
    (A B : V ≃L[ℝ] V) (ξ : V) :
    |weightedAffineMetricDiffusionSymbol σ A ξ - weightedAffineMetricDiffusionSymbol σ B ξ| ≤
      (2 * Real.pi) ^ 2 * (3 * ((‖A.symm.toContinuousLinearMap‖ + ‖B.symm.toContinuousLinearMap‖) *
        ‖A.symm.toContinuousLinearMap - B.symm.toContinuousLinearMap‖)) := by
  let Ai := A.symm.toContinuousLinearMap
  let Bi := B.symm.toContinuousLinearMap
  let G := (‖Ai‖ + ‖Bi‖) * ‖Ai - Bi‖
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hAdir (i : Fin 3) : ‖direction A i‖ ≤ ‖Ai‖ := by
    simpa only [Ai, direction, e, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one] using
      Ai.le_opNorm (e i)
  have hBdir (i : Fin 3) : ‖direction B i‖ ≤ ‖Bi‖ := by
    simpa only [Bi, direction, e, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one] using
      Bi.le_opNorm (e i)
  have hdiff (i : Fin 3) : ‖direction A i - direction B i‖ ≤ ‖Ai - Bi‖ := by
    simpa only [Ai, Bi, direction, e, ContinuousLinearMap.sub_apply,
      (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one] using (Ai - Bi).le_opNorm (e i)
  have hsumDir (i : Fin 3) : ‖direction A i + direction B i‖ ≤ ‖Ai‖ + ‖Bi‖ :=
    (norm_add_le _ _).trans (add_le_add (hAdir i) (hBdir i))
  have hterm (i : Fin 3) :
      |⟪ξ, direction A i⟫_ℝ ^ 2 - ⟪ξ, direction B i⟫_ℝ ^ 2| ≤ ‖ξ‖ ^ 2 * G := by
    rw [show ⟪ξ, direction A i⟫_ℝ ^ 2 - ⟪ξ, direction B i⟫_ℝ ^ 2 =
      (⟪ξ, direction A i⟫_ℝ - ⟪ξ, direction B i⟫_ℝ) *
        (⟪ξ, direction A i⟫_ℝ + ⟪ξ, direction B i⟫_ℝ) by ring,
      abs_mul, ← inner_sub_right, ← inner_add_right]
    calc
      _ ≤ (‖ξ‖ * ‖direction A i - direction B i‖) * (‖ξ‖ * ‖direction A i + direction B i‖) :=
        mul_le_mul (abs_real_inner_le_norm ξ _) (abs_real_inner_le_norm ξ _)
          (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (‖ξ‖ * ‖Ai - Bi‖) * (‖ξ‖ * (‖Ai‖ + ‖Bi‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hdiff i) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hsumDir i) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by dsimp only [G]; ring
  let S₁ := ∑ i : Fin 3, ⟪ξ, direction A i⟫_ℝ ^ 2
  let S₂ := ∑ i : Fin 3, ⟪ξ, direction B i⟫_ℝ ^ 2
  have hsum : |S₁ - S₂| ≤ 3 * (‖ξ‖ ^ 2 * G) := by
    dsimp only [S₁, S₂]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i : Fin 3, |⟪ξ, direction A i⟫_ℝ ^ 2 - ⟪ξ, direction B i⟫_ℝ ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, ‖ξ‖ ^ 2 * G := Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by simp [nsmul_eq_mul]
  let w := annularSobolevWeight (-σ - 1) ξ
  let c := (2 * Real.pi) ^ 2
  have hwc : 0 ≤ w * c := mul_nonneg (annularSobolevWeight_pos _ _).le (sq_nonneg _)
  change |w * -(c * S₁) - w * -(c * S₂)| ≤ c * (3 * G)
  rw [show w * -(c * S₁) - w * -(c * S₂) = -(w * c) * (S₁ - S₂) by ring,
    abs_mul, abs_neg, abs_of_nonneg hwc]
  calc
    _ ≤ (w * c) * (3 * (‖ξ‖ ^ 2 * G)) := mul_le_mul_of_nonneg_left hsum hwc
    _ = (c * (3 * G)) * (w * ‖ξ‖ ^ 2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by dsimp only [c, G]; positivity)
      (annularSobolevWeight_diffusion_radial_le_one hσ ξ)

/-- The exact diffusion operators vary locally Lipschitzly with the inverse frames. -/
theorem norm_affineBesselMetricDiffusion_sub_le {σ : ℝ} (hσ : 1 ≤ σ) (A B : V ≃L[ℝ] V) :
    ‖affineBesselMetricDiffusion σ hσ A - affineBesselMetricDiffusion σ hσ B‖ ≤
      (2 * Real.pi) ^ 2 * (3 * ((‖A.symm.toContinuousLinearMap‖ + ‖B.symm.toContinuousLinearMap‖) *
        ‖A.symm.toContinuousLinearMap - B.symm.toContinuousLinearMap‖)) := by
  unfold affineBesselMetricDiffusion
  refine norm_pointwiseL2Operator_sub_le
    (aestronglyMeasurable_diffusionCoordinateMultiplier σ A) (aestronglyMeasurable_diffusionCoordinateMultiplier σ B)
    (diffusionSymbolBound_nonneg A) (diffusionSymbolBound_nonneg B) (by positivity)
    (norm_diffusionCoordinateMultiplier_le hσ A) (norm_diffusionCoordinateMultiplier_le hσ B) ?_
  refine Eventually.of_forall fun ξ => ?_
  unfold diffusionCoordinateMultiplier
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (abs_weightedDiffusionSymbol_sub_le hσ A B ξ)

theorem tendsto_affineBesselMetricDiffusion {X : Type*} {l : Filter X}
    {σ : ℝ} (hσ : 1 ≤ σ) {A : X → V ≃L[ℝ] V} {B : V ≃L[ℝ] V}
    (hI : Tendsto (fun t => (A t).symm.toContinuousLinearMap) l (𝓝 B.symm.toContinuousLinearMap)) :
    Tendsto (fun t => affineBesselMetricDiffusion σ hσ (A t)) l (𝓝 (affineBesselMetricDiffusion σ hσ B)) := by
  have hconst : Tendsto (fun _ : X => B.symm.toContinuousLinearMap) l (𝓝 B.symm.toContinuousLinearMap) :=
    tendsto_const_nhds
  have hdiff : Tendsto (fun t => ‖(A t).symm.toContinuousLinearMap - B.symm.toContinuousLinearMap‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hI.sub hconst).norm
  have hbound := (((hI.norm.add hconst.norm).mul hdiff).const_mul 3).const_mul ((2 * Real.pi) ^ 2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun t => norm_affineBesselMetricDiffusion_sub_le hσ (A t) B)
    (by simpa only [mul_zero] using hbound)

/-- Continuity of the inverse frame gives operator-norm continuity of the diffusion. -/
theorem continuous_affineBesselMetricDiffusion {X : Type*} [TopologicalSpace X]
    {σ : ℝ} (hσ : 1 ≤ σ) {A : X → V ≃L[ℝ] V}
    (hI : Continuous fun t => (A t).symm.toContinuousLinearMap) :
    Continuous fun t => affineBesselMetricDiffusion σ hσ (A t) :=
  continuous_iff_continuousAt.mpr fun t => tendsto_affineBesselMetricDiffusion hσ (hI.tendsto t)

/-- Physical diffusion of the field represented by an order-two coordinate. -/
noncomputable def affinePhysicalMetricDiffusion (A : V ≃L[ℝ] V) : Packet →L[ℝ] Packet :=
  (@physicalFourierSobolevCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 0 le_rfl).comp
    (affineBesselMetricDiffusion 1 le_rfl A)

private theorem fourier_affinePhysicalMetricDiffusion (A : V ≃L[ℝ] V) (z : Packet) :
    𝓕 (affinePhysicalMetricDiffusion A z) = affineBesselMetricDiffusion 1 le_rfl A z := by
  let w := affineBesselMetricDiffusion 1 le_rfl A z
  change 𝓕 (physicalFourierSobolev 0 le_rfl w) = w
  rw [fourier_physicalFourierSobolev]
  apply Lp.ext
  filter_upwards [coeFn_lowerFourierSobolev 0 0 le_rfl w] with ξ hξ
  rw [hξ, sub_self, annularSobolevWeight_zero, one_smul]

private theorem weightedAffineMetricDiffusionSymbol_mul_weight (σ k : ℝ)
    (A : V ≃L[ℝ] V) (ξ : V) :
    weightedAffineMetricDiffusionSymbol σ A ξ * annularSobolevWeight k ξ =
      annularSobolevWeight (-σ - 1 + k) ξ * affineMetricDiffusionSymbol A ξ := by
  unfold weightedAffineMetricDiffusionSymbol
  rw [mul_right_comm, ← annularSobolevWeight_add]

/-- Diffusion from order one to negative order agrees with physical
    diffusion whenever an order-two coordinate is available. -/
theorem represents_affineBesselMetricDiffusion_of_orderTwo {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) {u z₁ z₂ : Packet} (h₁ : RepresentsFourierSobolev 1 u z₁)
    (h₂ : RepresentsFourierSobolev 2 u z₂) :
    RepresentsFourierSobolev (-σ) (affinePhysicalMetricDiffusion A z₂)
      (affineBesselMetricDiffusion σ hσ A z₁) := by
  change ∀ᵐ ξ ∂vol, affineBesselMetricDiffusion σ hσ A z₁ ξ =
    annularSobolevWeight (-σ) ξ • (𝓕 (affinePhysicalMetricDiffusion A z₂)) ξ
  rw [fourier_affinePhysicalMetricDiffusion]
  filter_upwards [coeFn_affineBesselMetricDiffusion hσ A z₁, coeFn_affineBesselMetricDiffusion le_rfl A z₂,
    h₁, h₂] with ξ ha hb h₁ξ h₂ξ
  let v := (𝓕 u : Packet) ξ
  rw [ha, hb, h₁ξ, h₂ξ]
  have h₁coeff : weightedAffineMetricDiffusionSymbol σ A ξ * annularSobolevWeight 1 ξ =
      annularSobolevWeight (-σ) ξ * affineMetricDiffusionSymbol A ξ := by
    rw [weightedAffineMetricDiffusionSymbol_mul_weight, show -σ - 1 + 1 = -σ by ring]
  have h₂coeff : weightedAffineMetricDiffusionSymbol 1 A ξ * annularSobolevWeight 2 ξ =
      affineMetricDiffusionSymbol A ξ := by
    rw [weightedAffineMetricDiffusionSymbol_mul_weight, show (-(1 : ℝ)) - 1 + 2 = 0 by norm_num,
      annularSobolevWeight_zero, one_mul]
  calc
    _ = (weightedAffineMetricDiffusionSymbol σ A ξ * annularSobolevWeight 1 ξ) • v :=
      smul_smul (weightedAffineMetricDiffusionSymbol σ A ξ) (annularSobolevWeight 1 ξ) v
    _ = (annularSobolevWeight (-σ) ξ * affineMetricDiffusionSymbol A ξ) • v :=
      congrArg (fun r : ℝ => r • v) h₁coeff
    _ = annularSobolevWeight (-σ) ξ • (affineMetricDiffusionSymbol A ξ • v) :=
      (smul_smul (annularSobolevWeight (-σ) ξ) (affineMetricDiffusionSymbol A ξ) v).symm
    _ = _ := congrArg (fun q : C³ => annularSobolevWeight (-σ) ξ • q)
      ((congrArg (fun r : ℝ => r • v) h₂coeff.symm).trans
        (smul_smul (weightedAffineMetricDiffusionSymbol 1 A ξ) (annularSobolevWeight 2 ξ) v).symm)

private theorem ofReal_smul_velocity (a : ℝ) (v : C³) : (a : ℂ) • v = a • v := by
  apply PiLp.ext
  intro i
  change (a : ℂ) * (v i) = a • v i
  exact Complex.real_smul.symm

private noncomputable def derivativeSymbol (d ξ : V) : ℂ :=
  (2 * Real.pi * Complex.I) * (⟪ξ, d⟫_ℝ : ℂ)

private theorem fourier_directionalSchwartz_apply (d : V) (f : 𝓢(V, C³)) (ξ : V) :
    (𝓕 (∂ₛ d f) : 𝓢(V, C³)) ξ = derivativeSymbol d ξ • (𝓕 f : 𝓢(V, C³)) ξ := by
  have ht : Function.HasTemperateGrowth (fun x : V => ⟪x, d⟫_ℝ) := by
    let T : V →L[ℝ] ℝ := innerSL ℝ d
    rw [show (fun x : V => ⟪x, d⟫_ℝ) = (T : V → ℝ) from
      funext fun x => (real_inner_comm x d).symm]
    exact T.hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  change (2 * Real.pi * Complex.I : ℂ) •
    SchwartzMap.smulLeftCLM C³ (fun x => ⟪x, d⟫_ℝ) (𝓕 f) ξ = _
  rw [SchwartzMap.smulLeftCLM_apply_apply ht]
  let w : C³ := (𝓕 f : 𝓢(V, C³)) ξ
  let c : ℂ := 2 * Real.pi * Complex.I
  calc
    c • (⟪ξ, d⟫_ℝ • w) = c • ((⟪ξ, d⟫_ℝ : ℂ) • w) :=
      congrArg (fun v : C³ => c • v) (ofReal_smul_velocity _ w).symm
    _ = _ := smul_smul c (⟪ξ, d⟫_ℝ : ℂ) w

private theorem fourier_affineSchwartzDiffusion_apply (A : V ≃L[ℝ] V)
    (f : 𝓢(V, C³)) (ξ : V) :
    (𝓕 (affineSchwartzDiffusion A f) : 𝓢(V, C³)) ξ =
      affineMetricDiffusionSymbol A ξ • (𝓕 f : 𝓢(V, C³)) ξ := by
  unfold affineSchwartzDiffusion
  rw [FourierTransform.fourier_sum]
  simp only [SchwartzMap.sum_apply, fourier_directionalSchwartz_apply, smul_smul]
  rw [← Finset.sum_smul, ← ofReal_smul_velocity]
  congr 1
  unfold affineMetricDiffusionSymbol
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let t : ℂ := ⟪ξ, direction A i⟫_ℝ
  change ((2 * Real.pi * Complex.I : ℂ) * t) * ((2 * Real.pi * Complex.I : ℂ) * t) =
    -((2 * Real.pi : ℂ) ^ 2 * t ^ 2)
  calc
    _ = (2 * Real.pi : ℂ) ^ 2 * t ^ 2 * Complex.I ^ 2 := by ring
    _ = _ := by rw [Complex.I_sq, mul_neg_one]

theorem affinePhysicalMetricDiffusion_apply_schwartz (A : V ≃L[ℝ] V)
    (f : 𝓢(V, C³)) {z : Packet} (hz : RepresentsFourierSobolev 2 (f.toLp 2 vol) z) :
    affinePhysicalMetricDiffusion A z = (affineSchwartzDiffusion A f).toLp 2 vol := by
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change 𝓕 (affinePhysicalMetricDiffusion A z) = 𝓕 ((affineSchwartzDiffusion A f).toLp 2 vol)
  rw [fourier_affinePhysicalMetricDiffusion, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  have hf : ((𝓕 (f.toLp 2 vol) : Packet) : V → C³) =ᵐ[vol] (𝓕 f : 𝓢(V, C³)) := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact SchwartzMap.coeFn_toLp (𝓕 f) 2 vol
  filter_upwards [coeFn_affineBesselMetricDiffusion le_rfl A z, hz, hf,
    SchwartzMap.coeFn_toLp (𝓕 (affineSchwartzDiffusion A f)) 2 vol] with ξ hL hzξ hfξ hDξ
  rw [hL, hzξ, hfξ, hDξ, fourier_affineSchwartzDiffusion_apply]
  let v : C³ := (𝓕 f : 𝓢(V, C³)) ξ
  have hc : weightedAffineMetricDiffusionSymbol 1 A ξ * annularSobolevWeight 2 ξ =
      affineMetricDiffusionSymbol A ξ := by
    rw [weightedAffineMetricDiffusionSymbol_mul_weight, show (-(1 : ℝ)) - 1 + 2 = 0 by norm_num,
      annularSobolevWeight_zero, one_mul]
  exact (smul_smul (weightedAffineMetricDiffusionSymbol 1 A ξ) (annularSobolevWeight 2 ξ) v).trans
    (congrArg (fun r : ℝ => r • v) hc)

/-- The Fourier multiplier represents the actual affine diffusion on
    Schwartz fields in the negative Sobolev coordinate. -/
theorem represents_affineBesselMetricDiffusion_schwartz {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (f : 𝓢(V, C³)) {z : Packet}
    (hz : RepresentsFourierSobolev 1 (f.toLp 2 vol) z) :
    RepresentsFourierSobolev (-σ) ((affineSchwartzDiffusion A f).toLp 2 vol)
      (affineBesselMetricDiffusion σ hσ A z) := by
  have hF (w : 𝓢(V, C³)) :
      ((𝓕 (w.toLp 2 vol) : Packet) : V → C³) =ᵐ[vol] (𝓕 w : 𝓢(V, C³)) := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact SchwartzMap.coeFn_toLp (𝓕 w) 2 vol
  filter_upwards [coeFn_affineBesselMetricDiffusion hσ A z, hz, hF f,
    hF (affineSchwartzDiffusion A f)] with ξ hL hzξ hf hDf
  change affineBesselMetricDiffusion σ hσ A z ξ =
    annularSobolevWeight (-σ) ξ • (𝓕 ((affineSchwartzDiffusion A f).toLp 2 vol) : Packet) ξ
  rw [hL, hzξ, hf, hDf, fourier_affineSchwartzDiffusion_apply]
  let w : C³ := (𝓕 f : 𝓢(V, C³)) ξ
  have hcoeff : weightedAffineMetricDiffusionSymbol σ A ξ * annularSobolevWeight 1 ξ =
      annularSobolevWeight (-σ) ξ * affineMetricDiffusionSymbol A ξ := by
    unfold weightedAffineMetricDiffusionSymbol
    rw [mul_right_comm, ← annularSobolevWeight_add, show -σ - 1 + 1 = -σ by ring]
  calc
    _ = (weightedAffineMetricDiffusionSymbol σ A ξ * annularSobolevWeight 1 ξ) • w :=
      smul_smul (weightedAffineMetricDiffusionSymbol σ A ξ) (annularSobolevWeight 1 ξ) w
    _ = (annularSobolevWeight (-σ) ξ * affineMetricDiffusionSymbol A ξ) • w :=
      congrArg (fun r : ℝ => r • w) hcoeff
    _ = _ := (smul_smul (annularSobolevWeight (-σ) ξ) (affineMetricDiffusionSymbol A ξ) w).symm

/-- Spatial diffusion commutes with the affine Leray projection at
    both Sobolev orders. -/
theorem affineBesselMetricDiffusion_leray_commute {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (G : C³ ≃L[ℂ] C³) (z : Packet) :
    affineBesselMetricDiffusion σ hσ A (affineBesselLerayCoordinate G z) =
      affineBesselLerayCoordinate G (affineBesselMetricDiffusion σ hσ A z) := by
  let L := affineBesselMetricDiffusion σ hσ A
  let P := affineBesselLerayCoordinate G
  apply Lp.ext
  filter_upwards [coeFn_affineBesselMetricDiffusion hσ A (P z), coeFn_affineBesselLerayCoordinate G z,
    coeFn_affineBesselLerayCoordinate G (L z), coeFn_affineBesselMetricDiffusion hσ A z] with
    ξ hLP hP hPL hL
  change L (P z) ξ = P (L z) ξ
  rw [hLP, hPL, hP, hL]
  let a := weightedAffineMetricDiffusionSymbol σ A ξ
  let Pξ := affineBesselLeraySymbol G ξ
  calc
    a • Pξ (z ξ) = (a : ℂ) • Pξ (z ξ) := (ofReal_smul_velocity _ _).symm
    _ = Pξ ((a : ℂ) • z ξ) := (Pξ.map_smul (a : ℂ) (z ξ)).symm
    _ = _ := congrArg Pξ (ofReal_smul_velocity a (z ξ))

/-- The commutator with a doubly projected operator is the unprojected
    commutator between the two Leray projections. The two anti-Wick
    operators act on the input and output Sobolev coordinates. -/
theorem affineBesselMetricDiffusion_projected_commutator {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (G : C³ ≃L[ℂ] C³) (Qpos Qneg : Packet →L[ℝ] Packet) :
    let L := affineBesselMetricDiffusion σ hσ A
    let P := affineBesselLerayCoordinate G
    L.comp (P.comp (Qpos.comp P)) - (P.comp (Qneg.comp P)).comp L =
      P.comp ((L.comp Qpos - Qneg.comp L).comp P) := by
  dsimp only
  ext1 z
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  rw [affineBesselMetricDiffusion_leray_commute hσ A G (Qpos (affineBesselLerayCoordinate G z)),
    affineBesselMetricDiffusion_leray_commute hσ A G z]

/-- The projected residual operator used for the diffusion term. -/
noncomputable def affineProjectedBesselDiffusion (σ : ℝ) (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) : Packet →L[ℝ] Packet :=
  let P := affineBesselLerayCoordinate G
  P.comp ((vectorAffineExpandingBesselDiffusion σ hσ A m ψ hψ).comp P)

theorem exists_norm_affineProjectedBesselDiffusion_le :
    ∃ C > (0 : ℝ), ∀ (σ : ℝ) (hσ : 1 ≤ σ) (A : V ≃L[ℝ] V) (G : C³ ≃L[ℂ] C³)
      (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1),
      ‖affineProjectedBesselDiffusion σ hσ A G m ψ hψ‖ ≤
        C / antiWickMaskRadius m * ‖A.symm.toContinuousLinearMap‖ *
          (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) ^ 2 := by
  obtain ⟨C, hC, hR⟩ := exists_norm_vectorAffineExpandingBesselDiffusion_le
  refine ⟨C, hC, fun σ hσ A G m ψ hψ => ?_⟩
  let P := affineBesselLerayCoordinate G
  let R := vectorAffineExpandingBesselDiffusion σ hσ A m ψ hψ
  let K := ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖
  let B := C / antiWickMaskRadius m * ‖A.symm.toContinuousLinearMap‖
  have hP : ‖P‖ ≤ K := norm_affineBesselLerayCoordinate_le G
  have hB : ‖R‖ ≤ B := hR σ hσ A m ψ hψ
  change ‖P.comp (R.comp P)‖ ≤ B * K ^ 2
  calc
    _ ≤ ‖P‖ * ‖R.comp P‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K * (B * K) :=
      mul_le_mul hP ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hB hP (norm_nonneg _) ((norm_nonneg _).trans hB)))
        (norm_nonneg _) ((norm_nonneg _).trans hP)
    _ = _ := by ring

/-- The projected diffusion residual is uniformly small when both
    frame factors are bounded. -/
theorem eventually_norm_affineProjectedBesselDiffusion_lt {M N ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ (σ : ℝ) (hσ : 1 ≤ σ) (A : V ≃L[ℝ] V) (G : C³ ≃L[ℂ] C³),
      ‖A.symm.toContinuousLinearMap‖ ≤ M →
      ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ ≤ N →
      ∀ (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1),
        ‖affineProjectedBesselDiffusion σ hσ A G m ψ hψ‖ < ε := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_affineProjectedBesselDiffusion_le
  have hlim : Tendsto (fun m => C * (antiWickMaskRadius m)⁻¹ * M * N ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_inv_antiWickMaskRadius.const_mul C).mul_const M).mul_const (N ^ 2)
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with m hm σ hσ A G hA hG ψ hψ
  have hc : 0 ≤ C / antiWickMaskRadius m := div_nonneg hC.le (pow_nonneg (by norm_num) _)
  calc
    _ ≤ C / antiWickMaskRadius m * ‖A.symm.toContinuousLinearMap‖ *
        (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) ^ 2 :=
      hbound σ hσ A G m ψ hψ
    _ ≤ C / antiWickMaskRadius m * M * N ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA hc)
        (pow_le_pow_left₀ (by positivity) hG 2) (sq_nonneg _) (mul_nonneg hc hM)
    _ < ε := by simpa only [div_eq_mul_inv] using hm

private theorem inner_affineBesselMetricDiffusion_compare {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (u v : Packet) :
    ⟪affineBesselMetricDiffusion σ hσ A u, v⟫_ℂ =
      ⟪u, affineBesselMetricDiffusion 1 le_rfl A (lowerFourierSobolev 1 σ hσ v)⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  let w := lowerFourierSobolev 1 σ hσ v
  filter_upwards [coeFn_affineBesselMetricDiffusion hσ A u,
    coeFn_affineBesselMetricDiffusion le_rfl A w, coeFn_lowerFourierSobolev 1 σ hσ v] with
    ξ hu hL hw
  change ⟪affineBesselMetricDiffusion σ hσ A u ξ, v ξ⟫_ℂ =
    ⟪u ξ, affineBesselMetricDiffusion 1 le_rfl A w ξ⟫_ℂ
  rw [hu, hL, show w ξ = _ from hw]
  let a := weightedAffineMetricDiffusionSymbol σ A ξ
  let b := weightedAffineMetricDiffusionSymbol 1 A ξ
  let c := annularSobolevWeight (1 - σ) ξ
  have hc : b * c = a := by
    dsimp only [a, b, c, weightedAffineMetricDiffusionSymbol]
    rw [mul_right_comm, ← annularSobolevWeight_add, show -1 - 1 + (1 - σ) = -σ - 1 by ring]
  calc
    ⟪a • u ξ, v ξ⟫_ℂ = ⟪(a : ℂ) • u ξ, v ξ⟫_ℂ :=
      congrArg (fun x : C³ => ⟪x, v ξ⟫_ℂ) (ofReal_smul_velocity a (u ξ)).symm
    _ = ⟪u ξ, (a : ℂ) • v ξ⟫_ℂ := by
      rw [inner_smul_left, inner_smul_right]
      exact congrArg (fun x : ℂ => x * ⟪u ξ, v ξ⟫_ℂ) (Complex.conj_ofReal a)
    _ = ⟪u ξ, a • v ξ⟫_ℂ := congrArg (fun x : C³ => ⟪u ξ, x⟫_ℂ) (ofReal_smul_velocity a (v ξ))
    _ = _ := congrArg (fun x : C³ => ⟪u ξ, x⟫_ℂ)
      ((congrArg (fun r : ℝ => r • v ξ) hc.symm).trans (smul_smul b c (v ξ)).symm)

private theorem real_inner_affineBesselMetricDiffusion_schwartz {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (u : Packet) (g : 𝓢(V, C³)) {v : Packet}
    (hv : RepresentsFourierSobolev σ (g.toLp 2 vol) v) :
    (⟪affineBesselMetricDiffusion σ hσ A u, v⟫_ℂ).re =
      (⟪physicalFourierSobolev 1 zero_le_one u, (affineSchwartzDiffusion A g).toLp 2 vol⟫_ℂ).re := by
  let w := affineBesselMetricDiffusion 1 le_rfl A (lowerFourierSobolev 1 σ hσ v)
  let d := (affineSchwartzDiffusion A g).toLp 2 vol
  let p := physicalFourierSobolev 1 zero_le_one u
  have h : (⟪w, u⟫_ℂ).re = (⟪d, p⟫_ℂ).re :=
    congrArg Complex.re (@inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ C³) _ _ _ _ _ (represents_physicalFourierSobolev 1 zero_le_one u)
      (represents_affineBesselMetricDiffusion_schwartz le_rfl A g (hv.lower hσ)))
  have hcomm (x y : Packet) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
    simpa only [Complex.conj_re] using congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) y x)
  exact (congrArg Complex.re (inner_affineBesselMetricDiffusion_compare hσ A u v)).trans
    ((hcomm u w).trans (h.trans (hcomm d p)))

/-- The vector diffusion commutator agrees with the two weighted
    anti-Wick compositions on the full Fourier Sobolev spaces. -/
theorem vectorAffineExpandingBesselDiffusion_eq_commutator {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) :
    let a := affineExpandingAntiWickMask A m
    let ha := measurable_affineExpandingAntiWickMask A m
    let hb := abs_affineExpandingAntiWickMask_le A m
    let Qpos := vectorPositiveBesselAntiWick ψ hψ 1 zero_le_one a ha hb
    let Qneg := vectorNegativeBesselAntiWick ψ hψ σ (zero_le_one.trans hσ) a ha hb
    let L := affineBesselMetricDiffusion σ hσ A
    vectorAffineExpandingBesselDiffusion σ hσ A m ψ hψ = L.comp Qpos - Qneg.comp L := by
  let a := affineExpandingAntiWickMask A m
  let ha := measurable_affineExpandingAntiWickMask A m
  let hb := abs_affineExpandingAntiWickMask_le A m
  let Qpos := vectorPositiveBesselAntiWick ψ hψ 1 zero_le_one a ha hb
  let Qneg := vectorNegativeBesselAntiWick ψ hψ σ (zero_le_one.trans hσ) a ha hb
  let Q := vectorShortTimeAntiWick ψ hψ a ha hb
  let L := affineBesselMetricDiffusion σ hσ A
  let K := vectorAffineExpandingBesselDiffusion σ hσ A m ψ hψ
  let M := L.comp Qpos - Qneg.comp L
  have htest (f g : 𝓢(V, C³)) (u v : Packet)
      (hu : RepresentsFourierSobolev 1 (f.toLp 2 vol) u)
      (hv : RepresentsFourierSobolev σ (g.toLp 2 vol) v) :
      (⟪K u, v⟫_ℂ).re = (⟪M u, v⟫_ℂ).re := by
    let d := (affineSchwartzDiffusion A f).toLp 2 vol
    have hd : L u = negativeBesselSnapshot σ (zero_le_one.trans hσ) d :=
      (represents_affineBesselMetricDiffusion_schwartz hσ A f hu).unique
        (represents_negativeBesselSnapshot σ (zero_le_one.trans hσ) d)
    have h₁ : (⟪L (Qpos u), v⟫_ℂ).re =
        (⟪Q (f.toLp 2 vol), (affineSchwartzDiffusion A g).toLp 2 vol⟫_ℂ).re := by
      rw [real_inner_affineBesselMetricDiffusion_schwartz hσ A (Qpos u) g hv,
        physical_vectorPositiveBesselAntiWick ψ hψ 1 zero_le_one a ha hb, ← hu.eq_physical zero_le_one]
    have h₂ : ⟪Qneg (L u), v⟫_ℂ = ⟪Q d, g.toLp 2 vol⟫_ℂ := by
      rw [hd, vectorNegativeBesselAntiWick_apply_snapshot ψ hψ σ (zero_le_one.trans hσ) a ha hb]
      exact @inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _
        (IsScalarTower.restrictScalars ℝ ℂ C³) _ _ _ _ _ hv
        (represents_negativeBesselSnapshot σ (zero_le_one.trans hσ) (Q d))
    change (⟪K u, v⟫_ℂ).re = (⟪L (Qpos u) - Qneg (L u), v⟫_ℂ).re
    rw [inner_sub_left, Complex.sub_re, h₁, h₂]
    simpa only [inner_sub_left, Complex.sub_re] using
      vectorAffineExpandingBesselDiffusion_schwartz hσ A m ψ f g hψ hu hv
  have hall : {u : Packet | ∃ f : 𝓢(V, C³), RepresentsFourierSobolev 1 (f.toLp 2 vol) u} ⊆
      {u : Packet | K u = M u} := by
    rintro u ⟨f, hu⟩
    letI : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
    apply ext_inner_right ℝ
    intro v
    change realSobolevResidualPairing (K u) v = realSobolevResidualPairing (M u) v
    have hs : {v : Packet | ∃ g : 𝓢(V, C³), RepresentsFourierSobolev σ (g.toLp 2 vol) v} ⊆
        {v : Packet | realSobolevResidualPairing (K u) v = realSobolevResidualPairing (M u) v} := by
      rintro w ⟨g, hg⟩
      exact htest f g u w hu hg
    exact closure_minimal hs (isClosed_eq (realSobolevResidualPairing (K u)).continuous
      (realSobolevResidualPairing (M u)).continuous) (dense_fourierSobolevCoordinates_schwartz σ v)
  change K = M
  ext1 u
  exact closure_minimal hall (isClosed_eq K.continuous M.continuous)
    (dense_fourierSobolevCoordinates_schwartz 1 u)

/-- The decaying residual is the diffusion commutator of the projected
    anti-Wick operator on the two Sobolev coordinates. -/
theorem affineProjectedBesselDiffusion_eq_commutator {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) :
    let a := affineExpandingAntiWickMask A m
    let ha := measurable_affineExpandingAntiWickMask A m
    let hb := abs_affineExpandingAntiWickMask_le A m
    let Qpos := vectorPositiveBesselAntiWick ψ hψ 1 zero_le_one a ha hb
    let Qneg := vectorNegativeBesselAntiWick ψ hψ σ (zero_le_one.trans hσ) a ha hb
    let L := affineBesselMetricDiffusion σ hσ A
    let P := affineBesselLerayCoordinate G
    affineProjectedBesselDiffusion σ hσ A G m ψ hψ =
      L.comp (P.comp (Qpos.comp P)) - (P.comp (Qneg.comp P)).comp L := by
  dsimp only [affineProjectedBesselDiffusion]
  rw [vectorAffineExpandingBesselDiffusion_eq_commutator hσ A m ψ hψ]
  exact (affineBesselMetricDiffusion_projected_commutator hσ A G _ _).symm

end NavierStokes
