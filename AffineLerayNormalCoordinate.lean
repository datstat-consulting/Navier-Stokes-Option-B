import AffineBesselLeray
import AffineMatrixLpLift

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

private noncomputable abbrev metric (D : C³ ≃L[ℂ] C³) : MatrixMap :=
  D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap

private noncomputable def lerayNormalSymbol (D : C³ ≃L[ℂ] C³) (ξ : V) : MatrixMap :=
  let z := affineFrequencyCovector ξ
  (innerSL ℂ z).smulRight ((Complex.ofReal (‖D z‖ ^ 2))⁻¹ • z)

private theorem lerayNormalSymbol_apply (D : C³ ≃L[ℂ] C³) (ξ : V) (a : C³) :
    let z := affineFrequencyCovector ξ
    lerayNormalSymbol D ξ a = (⟪z, a⟫_ℂ / Complex.ofReal (‖D z‖ ^ 2)) • z := by
  simp only [lerayNormalSymbol, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_smul, div_eq_mul_inv]

private theorem continuous_frequencyCovector : Continuous affineFrequencyCovector := by
  let P := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => ℂ)).symm
  exact P.continuous.comp (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)

private theorem measurable_lerayNormalSymbol (D : C³ ≃L[ℂ] C³) : Measurable (lerayNormalSymbol D) := by
  let z := affineFrequencyCovector
  let A := ContinuousLinearMap.smulRightL ℂ C³ C³
  have hleft : Continuous (fun ξ : V => A (innerSL ℂ (z ξ))) :=
    A.continuous.comp ((innerSL ℂ).continuous.comp continuous_frequencyCovector)
  have hright : Measurable (fun ξ : V => (Complex.ofReal (‖D (z ξ)‖ ^ 2))⁻¹ • z ξ) :=
    (Complex.continuous_ofReal.measurable.comp
      ((D.continuous.comp continuous_frequencyCovector).norm.measurable.pow_const 2)).inv.smul
        continuous_frequencyCovector.measurable
  have h := (continuous_fst.clm_apply continuous_snd :
    Continuous (fun u : (C³ →L[ℂ] MatrixMap) × C³ => u.1 u.2))
  exact h.measurable.comp (hleft.measurable.prodMk hright)

private theorem norm_lerayNormalSymbol_le (D : C³ ≃L[ℂ] C³) (ξ : V) :
    ‖lerayNormalSymbol D ξ‖ ≤ ‖D.symm.toContinuousLinearMap‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro a
  let z := affineFrequencyCovector ξ
  rw [lerayNormalSymbol_apply]
  change ‖(⟪z, a⟫_ℂ / Complex.ofReal (‖D z‖ ^ 2)) • z‖ ≤
    ‖D.symm.toContinuousLinearMap‖ ^ 2 * ‖a‖
  by_cases hz : z = 0
  · simp only [hz, smul_zero, norm_zero]
    positivity
  have hDz : D z ≠ 0 := fun h => hz (D.injective (h.trans D.map_zero.symm))
  have hInv : ‖z‖ ≤ ‖D.symm.toContinuousLinearMap‖ * ‖D z‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, D.symm_apply_apply] using
      D.symm.toContinuousLinearMap.le_opNorm (D z)
  have hden : 0 < ‖D z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hDz) _
  rw [norm_smul, norm_div, Complex.norm_of_nonneg hden.le]
  calc
    _ ≤ (‖z‖ * ‖a‖ / ‖D z‖ ^ 2) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (norm_inner_le_norm _ _) hden.le) (norm_nonneg _)
    _ = (‖z‖ ^ 2 / ‖D z‖ ^ 2) * ‖a‖ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (div_le_iff₀ hden).mpr
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hInv _

section ComplexOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [IsScalarTower ℝ ℂ H]

private noncomputable def restrictComplexOperator : (H →L[ℂ] H) →L[ℝ] H →L[ℝ] H :=
  ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ

private theorem norm_restrictComplexOperator (A : H →L[ℂ] H) :
    ‖restrictComplexOperator A‖ = ‖A‖ :=
  ContinuousLinearMap.norm_restrictScalars A

end ComplexOperator

private theorem frequencyScalarTower : IsScalarTower ℝ ℂ C³ :=
  IsScalarTower.restrictScalars ℝ ℂ C³

private noncomputable abbrev restrictMatrix :=
  @restrictComplexOperator C³ _ _ frequencyScalarTower

private theorem aestronglyMeasurable_lerayNormalSymbol (D : C³ ≃L[ℂ] C³) :
    AEStronglyMeasurable (fun ξ => restrictMatrix (lerayNormalSymbol D ξ)) vol :=
  restrictMatrix.continuous.comp_aestronglyMeasurable (measurable_lerayNormalSymbol D).aestronglyMeasurable

private theorem norm_real_lerayNormalSymbol_le (D : C³ ≃L[ℂ] C³) :
    ∀ᵐ ξ ∂vol, ‖restrictMatrix (lerayNormalSymbol D ξ)‖ ≤ ‖D.symm.toContinuousLinearMap‖ ^ 2 := by
  refine Eventually.of_forall fun ξ => ?_
  have h := @norm_restrictComplexOperator C³ _ _ frequencyScalarTower (lerayNormalSymbol D ξ)
  exact h.trans_le (norm_lerayNormalSymbol_le D ξ)

/-- The homogeneous normal multiplier divides the rank-one frequency
    symbol by its affine metric length squared. -/
noncomputable def affineLerayNormalCoordinate (D : C³ ≃L[ℂ] C³) : Packet →L[ℝ] Packet :=
  pointwiseL2Operator (fun ξ => restrictMatrix (lerayNormalSymbol D ξ))
    (aestronglyMeasurable_lerayNormalSymbol D) (sq_nonneg _) (norm_real_lerayNormalSymbol_le D)

theorem norm_affineLerayNormalCoordinate_le (D : C³ ≃L[ℂ] C³) :
    ‖affineLerayNormalCoordinate D‖ ≤ ‖D.symm.toContinuousLinearMap‖ ^ 2 :=
  norm_pointwiseL2Operator_le (aestronglyMeasurable_lerayNormalSymbol D)
    (sq_nonneg _) (norm_real_lerayNormalSymbol_le D)

private theorem ae_affineLerayNormalCoordinate (D : C³ ≃L[ℂ] C³) (u : Packet) :
    ∀ᵐ ξ ∂vol, affineLerayNormalCoordinate D u ξ = lerayNormalSymbol D ξ (u ξ) :=
  coeFn_pointwiseL2Operator (aestronglyMeasurable_lerayNormalSymbol D)
    (sq_nonneg _) (norm_real_lerayNormalSymbol_le D) u

/-- Multiplication by the constant coefficient of the raised metric. -/
noncomputable def affineLerayMetricCoordinate (D : C³ ≃L[ℂ] C³) : Packet →L[ℝ] Packet :=
  affineMatrixLpLift (metric D)

private theorem ae_affineLerayMetricCoordinate (D : C³ ≃L[ℂ] C³) (u : Packet) :
    ∀ᵐ ξ ∂vol, affineLerayMetricCoordinate D u ξ = metric D (u ξ) :=
  (metric D).coeFn_compLpL u

private theorem inner_metric (D : C³ ≃L[ℂ] C³) (x y : C³) :
    ⟪x, metric D y⟫_ℂ = ⟪D x, D y⟫_ℂ :=
  D.toContinuousLinearMap.adjoint_inner_right x (D y)

private theorem leraySymbol_eq_sub_normal (D : C³ ≃L[ℂ] C³) (ξ : V) (a : C³) :
    affineBesselLeraySymbol D ξ a = a - lerayNormalSymbol D ξ (metric D a) := by
  rw [affineBesselLeraySymbol_apply, lerayNormalSymbol_apply, inner_metric]

private theorem lerayNormalSymbol_sandwich (D E F : C³ ≃L[ℂ] C³) (ξ : V) (a : C³) :
    let z := affineFrequencyCovector ξ
    lerayNormalSymbol D ξ (metric F (lerayNormalSymbol E ξ a)) =
      ((⟪z, a⟫_ℂ / Complex.ofReal (‖E z‖ ^ 2)) *
        (Complex.ofReal (‖F z‖ ^ 2) / Complex.ofReal (‖D z‖ ^ 2))) • z := by
  intro z
  have hSelf : ⟪F z, F z⟫_ℂ = Complex.ofReal (‖F z‖ ^ 2) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [lerayNormalSymbol_apply E]
  rw [map_smul, map_smul, lerayNormalSymbol_apply D, inner_metric]
  change _ • (⟪F z, F z⟫_ℂ / _) • z = _
  rw [hSelf, smul_smul]

private theorem affineLerayNormalCoordinate_sandwich
    (D E F G : C³ ≃L[ℂ] C³)
    (h : ∀ ξ a, lerayNormalSymbol D ξ (metric F (lerayNormalSymbol E ξ a)) = lerayNormalSymbol G ξ a) :
    affineLerayNormalCoordinate D * affineLerayMetricCoordinate F * affineLerayNormalCoordinate E =
      affineLerayNormalCoordinate G := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [ae_affineLerayNormalCoordinate E u,
    ae_affineLerayMetricCoordinate F (affineLerayNormalCoordinate E u),
    ae_affineLerayNormalCoordinate D (affineLerayMetricCoordinate F (affineLerayNormalCoordinate E u)),
    ae_affineLerayNormalCoordinate G u] with ξ hE hF hD hG
  change affineLerayNormalCoordinate D (affineLerayMetricCoordinate F (affineLerayNormalCoordinate E u)) ξ =
    affineLerayNormalCoordinate G u ξ
  rw [hD, hF, hE, hG, h]

private theorem normal_mul_metric_mul_normal_right (D E : C³ ≃L[ℂ] C³) :
    affineLerayNormalCoordinate D * affineLerayMetricCoordinate E * affineLerayNormalCoordinate E =
      affineLerayNormalCoordinate D := by
  apply affineLerayNormalCoordinate_sandwich
  intro ξ a
  rw [lerayNormalSymbol_sandwich, lerayNormalSymbol_apply]
  let z := affineFrequencyCovector ξ
  by_cases hz : z = 0
  · simp only [z] at hz
    simp only [hz, smul_zero]
  have he : Complex.ofReal (‖E z‖ ^ 2) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr fun h => hz (E.injective (h.trans E.map_zero.symm))))
  congr 1
  change (⟪z, a⟫_ℂ / Complex.ofReal (‖E z‖ ^ 2)) *
    (Complex.ofReal (‖E z‖ ^ 2) / Complex.ofReal (‖D z‖ ^ 2)) =
      ⟪z, a⟫_ℂ / Complex.ofReal (‖D z‖ ^ 2)
  rw [← mul_div_assoc, div_mul_cancel₀ _ he]

private theorem normal_mul_metric_mul_normal_left (D E : C³ ≃L[ℂ] C³) :
    affineLerayNormalCoordinate D * affineLerayMetricCoordinate D * affineLerayNormalCoordinate E =
      affineLerayNormalCoordinate E := by
  apply affineLerayNormalCoordinate_sandwich
  intro ξ a
  rw [lerayNormalSymbol_sandwich, lerayNormalSymbol_apply]
  let z := affineFrequencyCovector ξ
  by_cases hz : z = 0
  · simp only [z] at hz
    simp only [hz, smul_zero]
  have hd : Complex.ofReal (‖D z‖ ^ 2) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr fun h => hz (D.injective (h.trans D.map_zero.symm))))
  rw [div_self hd, mul_one]

private theorem affineBesselLerayCoordinate_eq_sub_normal (D : C³ ≃L[ℂ] C³) :
    affineBesselLerayCoordinate D = 1 - affineLerayNormalCoordinate D * affineLerayMetricCoordinate D := by
  apply ContinuousLinearMap.ext
  intro u
  change affineBesselLerayCoordinate D u = u - affineLerayNormalCoordinate D (affineLerayMetricCoordinate D u)
  apply Lp.ext
  filter_upwards [coeFn_affineBesselLerayCoordinate D u, ae_affineLerayMetricCoordinate D u,
    ae_affineLerayNormalCoordinate D (affineLerayMetricCoordinate D u),
    Lp.coeFn_sub u (affineLerayNormalCoordinate D (affineLerayMetricCoordinate D u))] with ξ hP hM hN hSub
  rw [hP, hSub]
  change affineBesselLeraySymbol D ξ (u ξ) =
    u ξ - affineLerayNormalCoordinate D (affineLerayMetricCoordinate D u) ξ
  rw [hN, hM, leraySymbol_eq_sub_normal]

/-- The normal-coordinate variation follows the exact resolvent identity
    for the scalar elliptic denominator. -/
theorem affineLerayNormalCoordinate_sub (D E : C³ ≃L[ℂ] C³) :
    affineLerayNormalCoordinate D - affineLerayNormalCoordinate E =
      affineLerayNormalCoordinate D *
        (affineLerayMetricCoordinate E - affineLerayMetricCoordinate D) * affineLerayNormalCoordinate E := by
  rw [mul_sub, sub_mul, normal_mul_metric_mul_normal_right, normal_mul_metric_mul_normal_left]

private theorem leray_difference_algebra {A : Type*} [Ring A] (d e m n pd pe : A)
    (hd : pd = 1 - d * m) (he : pe = 1 - e * n)
    (h₁ : d * n * e = d) (h₂ : d * m * e = e) :
    pd - pe = d * (n - m) * pe := by
  rw [hd, he, mul_sub d, sub_mul, mul_sub (d * n), mul_sub (d * m), mul_one, mul_one,
    ← mul_assoc (d * n), ← mul_assoc (d * m), h₁, h₂]
  abel

/-- A change in the metric creates exactly the normal correction of the
    previously projected velocity. -/
theorem affineBesselLerayCoordinate_sub (D E : C³ ≃L[ℂ] C³) :
    affineBesselLerayCoordinate D - affineBesselLerayCoordinate E =
      affineLerayNormalCoordinate D *
        (affineLerayMetricCoordinate E - affineLerayMetricCoordinate D) * affineBesselLerayCoordinate E := by
  exact leray_difference_algebra _ _ _ _ _ _
    (affineBesselLerayCoordinate_eq_sub_normal D) (affineBesselLerayCoordinate_eq_sub_normal E)
    (normal_mul_metric_mul_normal_right D E) (normal_mul_metric_mul_normal_left D E)

#print axioms affineLerayNormalCoordinate_sub
#print axioms affineBesselLerayCoordinate_sub

end NavierStokes
