import AffineBesselMomentum
import AffineCutoffStress
import AffineLeray

/-!
# Affine Leray projection of the exterior stresses

In the affine covector coordinates the projection is the physical
orthogonal projection conjugated by the inverse transpose of the frame.
The scalar Bessel weight commutes with the matrix symbol. The same
projection therefore acts on the negative-order coordinate of divergence.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
noncomputable local instance : NormedSpace ℝ ComplexPressureStress := NormedSpace.complexToReal
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal

noncomputable def affineFrequencyCovector (ξ : V) : C³ :=
  WithLp.toLp 2 fun i => (ξ i : ℂ)

private theorem continuous_affineFrequencyCovector : Continuous affineFrequencyCovector := by
  let P := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => ℂ)).symm
  exact P.continuous.comp (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)

private theorem complexAffineOperator_leftInverse {A B : Space →L[ℝ] Space}
    (h : Function.LeftInverse B A) :
    Function.LeftInverse (complexAffineOperator B) (complexAffineOperator A) := by
  have hreal (v : Space) :
      complexAffineOperator B (complexAffineOperator A (complexAffineVelocity v)) =
        complexAffineVelocity v := by
    rw [complexAffineOperator_apply_real, complexAffineOperator_apply_real, h v]
  intro v
  have hsplit : v = complexAffineVelocity (fun j => (v j).re) +
      Complex.I • complexAffineVelocity (fun j => (v j).im) := by
    apply PiLp.ext
    intro j
    change v j = ((v j).re : ℂ) + Complex.I * ((v j).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  conv_lhs => rw [hsplit]
  simp only [map_add, map_smul, hreal]
  exact hsplit.symm

/-- The complex extension of the inverse transpose of the real frame
    used in the covector momentum equation. -/
noncomputable def affineFrameInverseTranspose (e : Space ≃L[ℝ] Space) : C³ ≃L[ℂ] C³ := by
  let A := complexAffineOperator (spatialTranspose e.symm.toContinuousLinearMap)
  let B := complexAffineOperator (spatialTranspose e.toContinuousLinearMap)
  exact
    { toLinearEquiv :=
        { toFun := A
          invFun := B
          left_inv := complexAffineOperator_leftInverse (spatialTranspose_symm_apply e.symm)
          right_inv := complexAffineOperator_leftInverse (spatialTranspose_symm_apply e)
          map_add' := A.map_add
          map_smul' := A.map_smul }
      continuous_toFun := A.continuous
      continuous_invFun := B.continuous }

theorem affineFrameInverseTranspose_apply_real (e : Space ≃L[ℝ] Space) (a : Space) :
    affineFrameInverseTranspose e (complexAffineVelocity a) =
      complexAffineVelocity (spatialTranspose e.symm.toContinuousLinearMap a) :=
  complexAffineOperator_apply_real _ _

theorem norm_affineFrameInverseTranspose_le (e : Space ≃L[ℝ] Space) :
    ‖(affineFrameInverseTranspose e).toContinuousLinearMap‖ ≤
      (‖complexAffineOperator‖ * ‖spatialTranspose‖) * ‖e.symm.toContinuousLinearMap‖ := by
  change ‖complexAffineOperator (spatialTranspose e.symm.toContinuousLinearMap)‖ ≤ _
  rw [mul_assoc]
  exact (complexAffineOperator.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (spatialTranspose.le_opNorm _) (norm_nonneg _))

theorem norm_affineFrameInverseTranspose_inv_le (e : Space ≃L[ℝ] Space) :
    ‖(affineFrameInverseTranspose e).symm.toContinuousLinearMap‖ ≤
      (‖complexAffineOperator‖ * ‖spatialTranspose‖) * ‖e.toContinuousLinearMap‖ :=
  norm_affineFrameInverseTranspose_le e.symm

private noncomputable def orthogonalLeraySymbol (z : C³) : C³ →L[ℂ] C³ :=
  ContinuousLinearMap.id ℂ C³ -
    (innerSL ℂ z).smulRight ((↑(‖z‖ ^ 2) : ℂ)⁻¹ • z)

private theorem orthogonalLeraySymbol_apply (z a : C³) :
    orthogonalLeraySymbol z a = a - (⟪z, a⟫_ℂ / (↑(‖z‖ ^ 2) : ℂ)) • z := by
  simp only [orthogonalLeraySymbol, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, div_eq_mul_inv]

private theorem inner_orthogonalLeraySymbol_eq_zero (z a : C³) :
    ⟪z, orthogonalLeraySymbol z a⟫_ℂ = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact inner_zero_left _
  have h : (↑(‖z‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  rw [orthogonalLeraySymbol_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change ⟪z, a⟫_ℂ - (⟪z, a⟫_ℂ / (↑(‖z‖ ^ 2) : ℂ)) * (↑‖z‖ : ℂ) ^ 2 = 0
  rw [← Complex.ofReal_pow, div_mul_cancel₀ _ h, sub_self]

private theorem norm_orthogonalLeraySymbol_apply_le (z a : C³) :
    ‖orthogonalLeraySymbol z a‖ ≤ ‖a‖ := by
  let b := orthogonalLeraySymbol z a
  let n : C³ := (⟪z, a⟫_ℂ / (↑(‖z‖ ^ 2) : ℂ)) • z
  have hb : b = a - n := orthogonalLeraySymbol_apply z a
  have hsum : n + b = a := by rw [hb]; abel
  have horth : ⟪n, b⟫_ℂ = 0 := by
    change ⟪(⟪z, a⟫_ℂ / (↑(‖z‖ ^ 2) : ℂ)) • z, orthogonalLeraySymbol z a⟫_ℂ = 0
    rw [inner_smul_left, inner_orthogonalLeraySymbol_eq_zero, mul_zero]
  have henergy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero n b horth
  rw [hsum] at henergy
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)

private theorem norm_orthogonalLeraySymbol_le (z : C³) : ‖orthogonalLeraySymbol z‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    simpa only [one_mul] using norm_orthogonalLeraySymbol_apply_le z a

private noncomputable def lerayUnitDirection (z : C³) : C³ :=
  (↑(‖z‖⁻¹) : ℂ) • z

private theorem norm_lerayUnitDirection_le_one (z : C³) : ‖lerayUnitDirection z‖ ≤ 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [lerayUnitDirection]
  rw [lerayUnitDirection, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private theorem norm_lerayUnitDirection_sub_le {z w : C³} (hz : z ≠ 0) :
    ‖lerayUnitDirection z - lerayUnitDirection w‖ ≤ 2 * (‖z - w‖ / ‖z‖) := by
  have hpz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [show lerayUnitDirection (0 : C³) = 0 by simp [lerayUnitDirection],
      sub_zero, div_self hpz.ne', mul_one]
    exact (norm_lerayUnitDirection_le_one z).trans (by norm_num)
  have hpw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have heq : lerayUnitDirection z - lerayUnitDirection w =
      (↑(‖z‖⁻¹) : ℂ) • (z - w) + ((↑(‖z‖⁻¹ - ‖w‖⁻¹) : ℂ)) • w := by
    simp only [lerayUnitDirection, Complex.ofReal_sub, smul_sub, sub_smul]
    abel
  have hs : |‖z‖⁻¹ - ‖w‖⁻¹| * ‖w‖ = |‖w‖ - ‖z‖| / ‖z‖ := by
    rw [show ‖z‖⁻¹ - ‖w‖⁻¹ = (‖w‖ - ‖z‖) / (‖z‖ * ‖w‖) by
      field_simp [hpz.ne', hpw.ne'], abs_div, abs_of_pos (mul_pos hpz hpw)]
    field_simp [hpz.ne', hpw.ne']
  rw [heq]
  calc
    _ ≤ ‖(↑(‖z‖⁻¹) : ℂ) • (z - w)‖ + ‖(↑(‖z‖⁻¹ - ‖w‖⁻¹) : ℂ) • w‖ :=
      norm_add_le _ _
    _ = ‖z - w‖ / ‖z‖ + |‖w‖ - ‖z‖| / ‖z‖ := by
      rw [norm_smul, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hpz.le),
        Complex.norm_real, Real.norm_eq_abs, hs, div_eq_inv_mul ‖z - w‖]
    _ ≤ 2 * (‖z - w‖ / ‖z‖) := by
      rw [two_mul]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        ((abs_norm_sub_norm_le w z).trans_eq (norm_sub_rev w z)) hpz.le)

private noncomputable def complementOfRankOne (u : C³) : C³ →L[ℂ] C³ :=
  ContinuousLinearMap.id ℂ C³ - (innerSL ℂ u).smulRight u

private theorem orthogonalLeraySymbol_eq_complementOfRankOne (z : C³) :
    orthogonalLeraySymbol z = complementOfRankOne (lerayUnitDirection z) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [orthogonalLeraySymbol_apply]
  simp only [complementOfRankOne, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, lerayUnitDirection, inner_smul_left,
    Complex.conj_ofReal, smul_smul]
  congr 1
  have he : ⟪z, a⟫_ℂ / (↑(‖z‖ ^ 2) : ℂ) =
      ((↑(‖z‖⁻¹) : ℂ) * ⟪z, a⟫_ℂ) * (↑(‖z‖⁻¹) : ℂ) := by
    rw [Complex.ofReal_pow, Complex.ofReal_inv, div_eq_mul_inv, ← inv_pow, pow_two]
    ring
  rw [he]

private theorem norm_complementOfRankOne_sub_le {u v : C³} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖complementOfRankOne u - complementOfRankOne v‖ ≤ 2 * ‖u - v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  have he : (complementOfRankOne u - complementOfRankOne v) a =
      ⟪v, a⟫_ℂ • (v - u) + ⟪v - u, a⟫_ℂ • u := by
    simp only [complementOfRankOne, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sub_left, smul_sub, sub_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖⟪v, a⟫_ℂ • (v - u)‖ + ‖⟪v - u, a⟫_ℂ • u‖ := norm_add_le _ _
    _ ≤ ‖a‖ * ‖v - u‖ + ‖v - u‖ * ‖a‖ := by
      rw [norm_smul, norm_smul]
      refine add_le_add (mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _))
        ((mul_le_of_le_one_right (norm_nonneg _) hu).trans (norm_inner_le_norm _ _))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hv (norm_nonneg a)
    _ = _ := by rw [norm_sub_rev v u]; ring

private theorem norm_orthogonalLeraySymbol_sub_le (D E : C³ ≃L[ℂ] C³) (a : C³) :
    ‖orthogonalLeraySymbol (D a) - orthogonalLeraySymbol (E a)‖ ≤
      4 * ‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap - E.toContinuousLinearMap‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, map_zero, sub_self, norm_zero]
    positivity
  have hDa : D a ≠ 0 := fun h => ha (D.injective (h.trans (D.map_zero).symm))
  have hDinv : ‖a‖ ≤ ‖D.symm.toContinuousLinearMap‖ * ‖D a‖ := by
    have h := D.symm.toContinuousLinearMap.le_opNorm (D a)
    rwa [ContinuousLinearEquiv.coe_coe, D.symm_apply_apply] at h
  have hquot : ‖D a - E a‖ / ‖D a‖ ≤
      ‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap - E.toContinuousLinearMap‖ := by
    apply (div_le_iff₀ (norm_pos_iff.mpr hDa)).2
    calc
      ‖D a - E a‖ ≤ ‖D.toContinuousLinearMap - E.toContinuousLinearMap‖ * ‖a‖ :=
        (D.toContinuousLinearMap - E.toContinuousLinearMap).le_opNorm a
      _ ≤ ‖D.toContinuousLinearMap - E.toContinuousLinearMap‖ *
          (‖D.symm.toContinuousLinearMap‖ * ‖D a‖) :=
        mul_le_mul_of_nonneg_left hDinv (norm_nonneg _)
      _ = _ := by ring
  rw [orthogonalLeraySymbol_eq_complementOfRankOne, orthogonalLeraySymbol_eq_complementOfRankOne]
  calc
    _ ≤ 2 * ‖lerayUnitDirection (D a) - lerayUnitDirection (E a)‖ :=
      norm_complementOfRankOne_sub_le (norm_lerayUnitDirection_le_one _) (norm_lerayUnitDirection_le_one _)
    _ ≤ 2 * (2 * (‖D a - E a‖ / ‖D a‖)) :=
      mul_le_mul_of_nonneg_left (norm_lerayUnitDirection_sub_le hDa) (by norm_num)
    _ ≤ _ := by
      rw [mul_assoc (4 : ℝ), ← mul_assoc (2 : ℝ) 2, show (2 : ℝ) * 2 = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left hquot (by norm_num)

private theorem measurable_orthogonalLeraySymbol : Measurable orthogonalLeraySymbol := by
  let A := ContinuousLinearMap.smulRightL ℂ C³ C³
  have hleft : Continuous (fun z : C³ => A (innerSL ℂ z)) :=
    A.continuous.comp (innerSL ℂ).continuous
  have hright : Measurable (fun z : C³ => (↑(‖z‖ ^ 2) : ℂ)⁻¹ • z) :=
    ((Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const 2)).inv).smul measurable_id
  have h := (continuous_fst.clm_apply continuous_snd :
    Continuous (fun z : (C³ →L[ℂ] C³ →L[ℂ] C³) × C³ => z.1 z.2))
  have hm : Measurable (fun z : C³ => A (innerSL ℂ z) ((↑(‖z‖ ^ 2) : ℂ)⁻¹ • z)) :=
    h.measurable.comp (hleft.measurable.prodMk hright)
  simpa only [orthogonalLeraySymbol, A, ContinuousLinearMap.smulRightL_apply_apply] using
    (measurable_const.sub hm : Measurable fun z : C³ =>
      ContinuousLinearMap.id ℂ C³ - A (innerSL ℂ z) ((↑(‖z‖ ^ 2) : ℂ)⁻¹ • z))

/-- The affine covector Leray symbol. The frame parameter `D` acts as
    the inverse transpose on covectors. -/
noncomputable def affineBesselLeraySymbol (D : C³ ≃L[ℂ] C³) (ξ : V) : C³ →L[ℂ] C³ :=
  D.symm.toContinuousLinearMap.comp
    ((orthogonalLeraySymbol (D (affineFrequencyCovector ξ))).comp D.toContinuousLinearMap)

/-- The pressure correction in affine coordinates has the transformed
    divergence in the numerator and the elliptic symbol in the denominator. -/
theorem affineBesselLeraySymbol_apply (D : C³ ≃L[ℂ] C³) (ξ : V) (a : C³) :
    affineBesselLeraySymbol D ξ a = a -
      (⟪D (affineFrequencyCovector ξ), D a⟫_ℂ /
        (↑(‖D (affineFrequencyCovector ξ)‖ ^ 2) : ℂ)) • affineFrequencyCovector ξ := by
  simp only [affineBesselLeraySymbol, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    orthogonalLeraySymbol_apply, map_sub, map_smul, ContinuousLinearEquiv.symm_apply_apply]

/-- On real covectors the Fourier symbol agrees with the Leray projection
    in the affine one-form equation. -/
theorem affineBesselLeraySymbol_apply_real (e : Space ≃L[ℝ] Space) (ξ : V) (v : Space) :
    affineBesselLeraySymbol (affineFrameInverseTranspose e) ξ (complexAffineVelocity v) =
      complexAffineVelocity (affineCovectorLeray e ξ.ofLp v) := by
  have hin (a b : Space) : ⟪complexAffineVelocity a, complexAffineVelocity b⟫_ℂ =
      (↑(dotVelocity a b) : ℂ) := by
    rw [PiLp.inner_apply, dotVelocity, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪(a i : ℂ), (b i : ℂ)⟫_ℂ = ↑(a i * b i)
    rw [RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  have hn (a : Space) : (↑(‖complexAffineVelocity a‖ ^ 2) : ℂ) = ↑(dotVelocity a a) := by
    rw [← hin, inner_self_eq_norm_sq_to_K]
    exact Complex.ofReal_pow _ _
  let A := spatialTranspose e.symm.toContinuousLinearMap
  have hg (a b : Space) : dotVelocity (A a) (A b) = dotVelocity a (affineSharp e b) :=
    dotVelocity_spatialTranspose e.symm.toContinuousLinearMap a (A b)
  have hξ : affineFrequencyCovector ξ = complexAffineVelocity ξ.ofLp := rfl
  rw [affineBesselLeraySymbol_apply, hξ, affineCovectorLeray_apply,
    affineFrameInverseTranspose_apply_real, affineFrameInverseTranspose_apply_real, hin, hn]
  change complexAffineVelocity v -
    ((↑(dotVelocity (A ξ.ofLp) (A v)) : ℂ) / ↑(dotVelocity (A ξ.ofLp) (A ξ.ofLp))) •
      complexAffineVelocity ξ.ofLp =
    complexAffineVelocity (v - (dotVelocity ξ.ofLp (affineSharp e v) /
      dotVelocity ξ.ofLp (affineSharp e ξ.ofLp)) • ξ.ofLp)
  rw [hg, hg, ← Complex.ofReal_div]
  apply PiLp.ext
  intro i
  let r := dotVelocity ξ.ofLp (affineSharp e v) / dotVelocity ξ.ofLp (affineSharp e ξ.ofLp)
  change (v i : ℂ) - (r : ℂ) * (ξ i : ℂ) = (↑(v i - r * ξ i) : ℂ)
  push_cast
  rfl

theorem affineBesselLeraySymbol_solenoidal (D : C³ ≃L[ℂ] C³) (ξ : V) (a : C³) :
    ⟪D (affineFrequencyCovector ξ), D (affineBesselLeraySymbol D ξ a)⟫_ℂ = 0 := by
  change ⟪D (affineFrequencyCovector ξ),
    D (D.symm (orthogonalLeraySymbol (D (affineFrequencyCovector ξ)) (D a)))⟫_ℂ = 0
  rw [D.apply_symm_apply, inner_orthogonalLeraySymbol_eq_zero]

theorem affineBesselLeraySymbol_idempotent (D : C³ ≃L[ℂ] C³) (ξ : V) (a : C³) :
    affineBesselLeraySymbol D ξ (affineBesselLeraySymbol D ξ a) = affineBesselLeraySymbol D ξ a := by
  rw [affineBesselLeraySymbol_apply D ξ (affineBesselLeraySymbol D ξ a),
    affineBesselLeraySymbol_solenoidal, zero_div, zero_smul, sub_zero]

theorem affineBesselLeraySymbol_kills_pressure (D : C³ ≃L[ℂ] C³) (ξ : V) :
    affineBesselLeraySymbol D ξ (affineFrequencyCovector ξ) = 0 := by
  by_cases h : D (affineFrequencyCovector ξ) = 0
  · have hξ : affineFrequencyCovector ξ = 0 := D.injective (h.trans (map_zero D).symm)
    rw [hξ, map_zero]
  · have hden : (↑(‖D (affineFrequencyCovector ξ)‖ ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr h))
    rw [affineBesselLeraySymbol_apply, inner_self_eq_norm_sq_to_K]
    change affineFrequencyCovector ξ - (((↑‖D (affineFrequencyCovector ξ)‖ : ℂ) ^ 2) /
      (↑(‖D (affineFrequencyCovector ξ)‖ ^ 2) : ℂ)) • affineFrequencyCovector ξ = 0
    rw [← Complex.ofReal_pow, div_self hden, one_smul, sub_self]

private theorem norm_affineBesselLeraySymbol_le (D : C³ ≃L[ℂ] C³) (ξ : V) :
    ‖affineBesselLeraySymbol D ξ‖ ≤ ‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  change ‖D.symm (orthogonalLeraySymbol (D (affineFrequencyCovector ξ)) (D a))‖ ≤ _
  calc
    _ ≤ ‖D.symm.toContinuousLinearMap‖ * ‖orthogonalLeraySymbol (D (affineFrequencyCovector ξ)) (D a)‖ :=
      D.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖D.symm.toContinuousLinearMap‖ * (‖D.toContinuousLinearMap‖ * ‖a‖) :=
      mul_le_mul_of_nonneg_left
        ((norm_orthogonalLeraySymbol_apply_le _ _).trans (D.toContinuousLinearMap.le_opNorm a)) (norm_nonneg _)
    _ = _ := by rw [mul_assoc]

private theorem norm_affineFrequencyCovector (ξ : V) : ‖affineFrequencyCovector ξ‖ = ‖ξ‖ := by
  have h : ‖affineFrequencyCovector ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun t : ℝ => t ^ 2) (Complex.norm_real (ξ i))
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

/-- The affine Leray symbol varies at most linearly with a frequency displacement
    when the input frequency is bounded away from the origin. -/
theorem norm_affineBesselLeraySymbol_frequency_sub_le (D : C³ ≃L[ℂ] C³)
    {r : ℝ} (hr : 0 < r) {η : V} (hη : r ≤ ‖η‖) (ξ : V) :
    ‖affineBesselLeraySymbol D ξ - affineBesselLeraySymbol D η‖ ≤
      (4 * (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖) ^ 2 / r) * ‖ξ - η‖ := by
  let d := D.toContinuousLinearMap
  let a := D.symm.toContinuousLinearMap
  let z := D (affineFrequencyCovector η)
  let w := D (affineFrequencyCovector ξ)
  have hz : z ≠ 0 := by
    intro hz
    have h := D.injective (hz.trans D.map_zero.symm)
    have hnorm : ‖η‖ = 0 := by rw [← norm_affineFrequencyCovector, h, norm_zero]
    linarith
  have hdiff : ‖z - w‖ ≤ ‖d‖ * ‖ξ - η‖ := by
    have hc : affineFrequencyCovector (η - ξ) =
        affineFrequencyCovector η - affineFrequencyCovector ξ := by
      apply PiLp.ext
      intro i
      exact Complex.ofReal_sub (η i) (ξ i)
    have h := d.le_opNorm (affineFrequencyCovector (η - ξ))
    rw [norm_affineFrequencyCovector, norm_sub_rev η ξ, hc, map_sub] at h
    exact h
  have hlow : r ≤ ‖a‖ * ‖z‖ := by
    have h := a.le_opNorm z
    change ‖D.symm (D (affineFrequencyCovector η))‖ ≤ _ at h
    rw [D.symm_apply_apply, norm_affineFrequencyCovector] at h
    exact hη.trans h
  have hdir : ‖z - w‖ / ‖z‖ ≤ (‖a‖ * ‖d‖ / r) * ‖ξ - η‖ := by
    apply (div_le_iff₀ (norm_pos_iff.mpr hz)).2
    calc
      _ ≤ ‖d‖ * ‖ξ - η‖ := hdiff
      _ = (‖d‖ * ‖ξ - η‖ / r) * r := (div_mul_cancel₀ _ hr.ne').symm
      _ ≤ (‖d‖ * ‖ξ - η‖ / r) * (‖a‖ * ‖z‖) := by
        exact mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = _ := by ring
  have horth : ‖orthogonalLeraySymbol w - orthogonalLeraySymbol z‖ ≤
      (4 * (‖a‖ * ‖d‖ / r)) * ‖ξ - η‖ := by
    rw [orthogonalLeraySymbol_eq_complementOfRankOne, orthogonalLeraySymbol_eq_complementOfRankOne,
      norm_sub_rev]
    calc
      _ ≤ 2 * ‖lerayUnitDirection z - lerayUnitDirection w‖ :=
        norm_complementOfRankOne_sub_le (norm_lerayUnitDirection_le_one _) (norm_lerayUnitDirection_le_one _)
      _ ≤ 2 * (2 * (‖z - w‖ / ‖z‖)) := by
        exact mul_le_mul_of_nonneg_left (norm_lerayUnitDirection_sub_le hz) (by norm_num)
      _ ≤ 2 * (2 * ((‖a‖ * ‖d‖ / r) * ‖ξ - η‖)) := by gcongr
      _ = _ := by ring
  have heq : affineBesselLeraySymbol D ξ - affineBesselLeraySymbol D η =
      a.comp ((orthogonalLeraySymbol w - orthogonalLeraySymbol z).comp d) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [affineBesselLeraySymbol, w, z, a, d, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, map_sub]
  rw [heq]
  calc
    _ ≤ ‖a‖ * ‖(orthogonalLeraySymbol w - orthogonalLeraySymbol z).comp d‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖a‖ * (((4 * (‖a‖ * ‖d‖ / r)) * ‖ξ - η‖) * ‖d‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right horth (norm_nonneg _))
    _ = _ := by change ‖a‖ * _ = (4 * (‖a‖ * ‖d‖) ^ 2 / r) * ‖ξ - η‖; ring

/-- Operator-norm control of the affine Leray perturbation in terms of
    the frame maps and their inverses. -/
noncomputable def affineLerayPerturbationBound (D E : C³ ≃L[ℂ] C³) : ℝ :=
  (‖D.symm.toContinuousLinearMap‖ + 4 * ‖D.symm.toContinuousLinearMap‖ ^ 2 * ‖E.toContinuousLinearMap‖) *
      ‖D.toContinuousLinearMap - E.toContinuousLinearMap‖ +
    ‖D.symm.toContinuousLinearMap - E.symm.toContinuousLinearMap‖ * ‖E.toContinuousLinearMap‖

theorem affineLerayPerturbationBound_nonneg (D E : C³ ≃L[ℂ] C³) :
    0 ≤ affineLerayPerturbationBound D E := by
  unfold affineLerayPerturbationBound
  positivity

private theorem norm_affineBesselLeraySymbol_sub_le (D E : C³ ≃L[ℂ] C³) (ξ : V) :
    ‖affineBesselLeraySymbol D ξ - affineBesselLeraySymbol E ξ‖ ≤ affineLerayPerturbationBound D E := by
  let d := D.toContinuousLinearMap
  let e := E.toContinuousLinearMap
  let a := D.symm.toContinuousLinearMap
  let b := E.symm.toContinuousLinearMap
  let P := orthogonalLeraySymbol (D (affineFrequencyCovector ξ))
  let R := orthogonalLeraySymbol (E (affineFrequencyCovector ξ))
  have hP : ‖P‖ ≤ 1 := norm_orthogonalLeraySymbol_le _
  have hR : ‖R‖ ≤ 1 := norm_orthogonalLeraySymbol_le _
  have hPR : ‖P - R‖ ≤ 4 * ‖a‖ * ‖d - e‖ := norm_orthogonalLeraySymbol_sub_le D E _
  have heq : affineBesselLeraySymbol D ξ - affineBesselLeraySymbol E ξ =
      a.comp (P.comp (d - e)) + a.comp ((P - R).comp e) + (a - b).comp (R.comp e) := by
    apply ContinuousLinearMap.ext
    intro x
    change a (P (d x)) - b (R (e x)) = _
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, map_sub]
    abel
  have hcomp {A B : C³ →L[ℂ] C³} {C : ℝ} (hA : ‖A‖ ≤ C) : ‖A.comp B‖ ≤ C * ‖B‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have h₁ : ‖a.comp (P.comp (d - e))‖ ≤ ‖a‖ * ‖d - e‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa only [one_mul] using hcomp (B := d - e) hP
  have h₂ : ‖a.comp ((P - R).comp e)‖ ≤ ‖a‖ * (4 * ‖a‖ * ‖d - e‖ * ‖e‖) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hcomp (B := e) hPR) (norm_nonneg _))
  have h₃ : ‖(a - b).comp (R.comp e)‖ ≤ ‖a - b‖ * ‖e‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa only [one_mul] using hcomp (B := e) hR
  rw [heq]
  calc
    _ ≤ (‖a.comp (P.comp (d - e))‖ + ‖a.comp ((P - R).comp e)‖) + ‖(a - b).comp (R.comp e)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖a‖ * ‖d - e‖ + ‖a‖ * (4 * ‖a‖ * ‖d - e‖ * ‖e‖) + ‖a - b‖ * ‖e‖ :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by
      change _ = (‖a‖ + 4 * ‖a‖ ^ 2 * ‖e‖) * ‖d - e‖ + ‖a - b‖ * ‖e‖
      ring

private theorem measurable_affineBesselLeraySymbol (D : C³ ≃L[ℂ] C³) :
    Measurable (affineBesselLeraySymbol D) := by
  let comp := ContinuousLinearMap.compL ℂ C³ C³ C³
  let A := (comp D.symm.toContinuousLinearMap).comp (comp.flip D.toContinuousLinearMap)
  have h := measurable_orthogonalLeraySymbol.comp
    (D.continuous.comp continuous_affineFrequencyCovector).measurable
  exact A.continuous.measurable.comp h

section ComplexOperator

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]

private noncomputable def realComplexOperator : (F →L[ℂ] F) →L[ℝ] F →L[ℝ] F :=
  ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ

private theorem norm_realComplexOperator (A : F →L[ℂ] F) : ‖realComplexOperator A‖ = ‖A‖ :=
  ContinuousLinearMap.norm_restrictScalars A

end ComplexOperator

private theorem affineVelocityScalarTower : IsScalarTower ℝ ℂ C³ :=
  IsScalarTower.restrictScalars ℝ ℂ C³

private noncomputable abbrev realAffineLeraySymbol (D : C³ ≃L[ℂ] C³) (ξ : V) : C³ →L[ℝ] C³ :=
  @realComplexOperator C³ _ _ affineVelocityScalarTower (affineBesselLeraySymbol D ξ)

private theorem aestronglyMeasurable_affineBesselLeraySymbol (D : C³ ≃L[ℂ] C³) :
    AEStronglyMeasurable (realAffineLeraySymbol D) (volume : Measure V) :=
  (@realComplexOperator C³ _ _ affineVelocityScalarTower).continuous.comp_aestronglyMeasurable
    (measurable_affineBesselLeraySymbol D).aestronglyMeasurable

private theorem norm_restrictScalars_affineBesselLeraySymbol_le (D : C³ ≃L[ℂ] C³) :
    ∀ᵐ ξ ∂(volume : Measure V), ‖realAffineLeraySymbol D ξ‖ ≤
      ‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖ :=
  Eventually.of_forall fun ξ => (@norm_realComplexOperator C³ _ _ affineVelocityScalarTower
    (affineBesselLeraySymbol D ξ)).trans_le (norm_affineBesselLeraySymbol_le D ξ)

/-- The Leray multiplier acts directly on the weighted Fourier
    coordinate of a velocity or a momentum term. -/
noncomputable def affineBesselLerayCoordinate (D : C³ ≃L[ℂ] C³) : L² C³ →L[ℝ] L² C³ :=
  pointwiseL2Operator (realAffineLeraySymbol D)
    (aestronglyMeasurable_affineBesselLeraySymbol D) (by positivity)
    (norm_restrictScalars_affineBesselLeraySymbol_le D)

theorem coeFn_affineBesselLerayCoordinate (D : C³ ≃L[ℂ] C³) (z : L² C³) :
    (affineBesselLerayCoordinate D z : V → C³) =ᵐ[volume] fun ξ => affineBesselLeraySymbol D ξ (z ξ) :=
  coeFn_pointwiseL2Operator (aestronglyMeasurable_affineBesselLeraySymbol D)
    (by positivity) (norm_restrictScalars_affineBesselLeraySymbol_le D) z

theorem affineBesselLerayCoordinate_idempotent (D : C³ ≃L[ℂ] C³) (z : L² C³) :
    affineBesselLerayCoordinate D (affineBesselLerayCoordinate D z) = affineBesselLerayCoordinate D z := by
  apply Lp.ext
  filter_upwards [coeFn_affineBesselLerayCoordinate D (affineBesselLerayCoordinate D z),
    coeFn_affineBesselLerayCoordinate D z] with ξ hP hz
  rw [hP, hz, affineBesselLeraySymbol_idempotent]

theorem norm_affineBesselLerayCoordinate_le (D : C³ ≃L[ℂ] C³) :
    ‖affineBesselLerayCoordinate D‖ ≤ ‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖ :=
  norm_pointwiseL2Operator_le (aestronglyMeasurable_affineBesselLeraySymbol D)
    (by positivity) (norm_restrictScalars_affineBesselLeraySymbol_le D)

/-- The affine Leray projection in physical `L²` coordinates. -/
noncomputable def affinePhysicalLeray (D : C³ ≃L[ℂ] C³) : L² C³ →L[ℝ] L² C³ := by
  letI : IsScalarTower ℝ ℂ (L² C³) := IsScalarTower.restrictScalars ℝ ℂ (L² C³)
  let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.restrictScalars ℝ
  exact T.symm.toContinuousLinearMap.comp ((affineBesselLerayCoordinate D).comp T.toContinuousLinearMap)

theorem fourier_affinePhysicalLeray (D : C³ ≃L[ℂ] C³) (u : L² C³) :
    𝓕 (affinePhysicalLeray D u) = affineBesselLerayCoordinate D (𝓕 u) :=
  (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _

theorem norm_affinePhysicalLeray_le (D : C³ ≃L[ℂ] C³) :
    ‖affinePhysicalLeray D‖ ≤ ‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [← (Lp.fourierTransformₗᵢ V C³).norm_map (affinePhysicalLeray D u)]
  change ‖(𝓕 (affinePhysicalLeray D u) : L² C³)‖ ≤ _
  rw [fourier_affinePhysicalLeray, ← (Lp.fourierTransformₗᵢ V C³).norm_map u]
  exact (affineBesselLerayCoordinate D).le_of_opNorm_le (norm_affineBesselLerayCoordinate_le D) _

/-- The same Leray multiplier acts at every Fourier Sobolev order. -/
theorem RepresentsFourierSobolev.affineLeray {s : ℝ} {u z : L² C³}
    (h : RepresentsFourierSobolev s u z) (D : C³ ≃L[ℂ] C³) :
    RepresentsFourierSobolev s (affinePhysicalLeray D u) (affineBesselLerayCoordinate D z) := by
  filter_upwards [h, coeFn_affineBesselLerayCoordinate D z,
    coeFn_affineBesselLerayCoordinate D (𝓕 u)] with ξ hz hP hPu
  change affineBesselLerayCoordinate D z ξ =
    annularSobolevWeight s ξ • (𝓕 (affinePhysicalLeray D u) : L² C³) ξ
  rw [fourier_affinePhysicalLeray, hP, hPu, hz]
  exact (realAffineLeraySymbol D ξ).map_smul (annularSobolevWeight s ξ) ((𝓕 u : L² C³) ξ)

theorem affineBesselLerayCoordinate_negativeBesselSnapshot (D : C³ ≃L[ℂ] C³)
    (s : ℝ) (hs : 0 ≤ s) (u : L² C³) :
    affineBesselLerayCoordinate D (negativeBesselSnapshot s hs u) =
      negativeBesselSnapshot s hs (affinePhysicalLeray D u) :=
  ((represents_negativeBesselSnapshot s hs u).affineLeray D).unique
    (represents_negativeBesselSnapshot s hs (affinePhysicalLeray D u))

theorem norm_affineBesselLerayCoordinate_sub_le (D E : C³ ≃L[ℂ] C³) :
    ‖affineBesselLerayCoordinate D - affineBesselLerayCoordinate E‖ ≤ affineLerayPerturbationBound D E := by
  refine norm_pointwiseL2Operator_sub_le
    (aestronglyMeasurable_affineBesselLeraySymbol D) (aestronglyMeasurable_affineBesselLeraySymbol E)
    (by positivity) (by positivity) (affineLerayPerturbationBound_nonneg D E)
    (norm_restrictScalars_affineBesselLeraySymbol_le D) (norm_restrictScalars_affineBesselLeraySymbol_le E) ?_
  refine Eventually.of_forall fun ξ => ?_
  let A := @realComplexOperator C³ _ _ affineVelocityScalarTower
  change ‖A (affineBesselLeraySymbol D ξ) - A (affineBesselLeraySymbol E ξ)‖ ≤ _
  rw [← map_sub]
  exact (@norm_realComplexOperator C³ _ _ affineVelocityScalarTower _).trans_le
    (norm_affineBesselLeraySymbol_sub_le D E ξ)

theorem tendsto_affineBesselLerayCoordinate {X : Type*} {l : Filter X}
    {D : X → C³ ≃L[ℂ] C³} {E : C³ ≃L[ℂ] C³}
    (hD : Tendsto (fun x => (D x).toContinuousLinearMap) l (𝓝 E.toContinuousLinearMap))
    (hI : Tendsto (fun x => (D x).symm.toContinuousLinearMap) l (𝓝 E.symm.toContinuousLinearMap)) :
    Tendsto (fun x => affineBesselLerayCoordinate (D x)) l (𝓝 (affineBesselLerayCoordinate E)) := by
  have hd : Tendsto (fun x => ‖(D x).toContinuousLinearMap - E.toContinuousLinearMap‖) l (𝓝 0) := by
    have he : Tendsto (fun _ : X => E.toContinuousLinearMap) l (𝓝 E.toContinuousLinearMap) :=
      tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hD.sub he).norm
  have hi : Tendsto (fun x => ‖(D x).symm.toContinuousLinearMap - E.symm.toContinuousLinearMap‖) l (𝓝 0) := by
    have he : Tendsto (fun _ : X => E.symm.toContinuousLinearMap) l (𝓝 E.symm.toContinuousLinearMap) :=
      tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hI.sub he).norm
  have hC : Tendsto (fun x => affineLerayPerturbationBound (D x) E) l (𝓝 0) := by
    have h₄ : Tendsto (fun _ : X => (4 : ℝ)) l (𝓝 4) := tendsto_const_nhds
    have he : Tendsto (fun _ : X => ‖E.toContinuousLinearMap‖) l (𝓝 ‖E.toContinuousLinearMap‖) :=
      tendsto_const_nhds
    have h := ((hI.norm.add ((h₄.mul (hI.norm.pow 2)).mul he)).mul hd).add (hi.mul he)
    simpa only [affineLerayPerturbationBound, mul_zero, zero_mul, add_zero] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun x => norm_affineBesselLerayCoordinate_sub_le (D x) E) hC

theorem continuous_affineBesselLerayCoordinate {X : Type*} [TopologicalSpace X]
    {D : X → C³ ≃L[ℂ] C³}
    (hD : Continuous fun x => (D x).toContinuousLinearMap)
    (hI : Continuous fun x => (D x).symm.toContinuousLinearMap) :
    Continuous fun x => affineBesselLerayCoordinate (D x) :=
  continuous_iff_continuousAt.mpr fun x =>
    tendsto_affineBesselLerayCoordinate (hD.tendsto x) (hI.tendsto x)

noncomputable def affineStressColumn (i : Fin 3) : ComplexPressureStress →L[ℂ] C³ :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (j, i))

theorem norm_affineStressColumn_le (i : Fin 3) : ‖affineStressColumn i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro S
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  change (∑ j : Fin 3, ‖S (j, i)‖ ^ 2) ≤ ∑ j : Fin 3, ∑ k : Fin 3, ‖S (j, k)‖ ^ 2
  exact Finset.sum_le_sum fun j _ => Finset.single_le_sum (fun k _ => sq_nonneg ‖S (j, k)‖) (Finset.mem_univ i)

private noncomputable def stressFlux (S : L² ComplexPressureStress) (i : Fin 3) : L² C³ :=
  (affineStressColumn i).compLpL 2 (volume : Measure V) S

private theorem norm_stressFlux_apply_le (S : L² ComplexPressureStress) : ‖stressFlux S‖ ≤ ‖S‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg S)).mpr
  intro i
  let A := (affineStressColumn i).compLpL 2 (volume : Measure V)
  change ‖A S‖ ≤ ‖S‖
  have hA : ‖A‖ ≤ 1 := (affineStressColumn i).norm_compLpL_le.trans (norm_affineStressColumn_le i)
  simpa only [one_mul] using A.le_of_opNorm_le hA S

private noncomputable abbrev covectorBesselDivergence :=
  @besselFluxDivergence C³ _ _ _ affineVelocityScalarTower

/-- The projected stress divergence in order `-σ`. -/
noncomputable def affineBesselStressDivergence (D : C³ ≃L[ℂ] C³) (σ : ℝ) (hσ : 1 ≤ σ)
    (S : L² ComplexPressureStress) : L² C³ :=
  affineBesselLerayCoordinate D (covectorBesselDivergence σ hσ (stressFlux S))

theorem affineBesselStressDivergence_eq_sum (D : C³ ≃L[ℂ] C³) (σ : ℝ) (hσ : 1 ≤ σ)
    (S : L² ComplexPressureStress) :
    affineBesselStressDivergence D σ hσ S = affineBesselLerayCoordinate D
      (∑ i, @besselFluxDerivative C³ _ _ _ affineVelocityScalarTower σ hσ i
        ((affineStressColumn i).compLpL 2 volume S)) := by
  simp only [affineBesselStressDivergence, besselFluxDivergence, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, stressFlux]

theorem affineBesselStressDivergence_add (D : C³ ≃L[ℂ] C³) (σ : ℝ) (hσ : 1 ≤ σ)
    (S T : L² ComplexPressureStress) :
    affineBesselStressDivergence D σ hσ (S + T) =
      affineBesselStressDivergence D σ hσ S + affineBesselStressDivergence D σ hσ T := by
  have hflux : stressFlux (S + T) = stressFlux S + stressFlux T :=
    funext fun i => map_add ((affineStressColumn i).compLpL 2 (volume : Measure V)) S T
  simp only [affineBesselStressDivergence, hflux, map_add]

theorem affineBesselStressDivergence_solenoidal (D : C³ ≃L[ℂ] C³) (σ : ℝ) (hσ : 1 ≤ σ)
    (S : L² ComplexPressureStress) :
    ∀ᵐ ξ ∂(volume : Measure V),
      ⟪D (affineFrequencyCovector ξ), D (affineBesselStressDivergence D σ hσ S ξ)⟫_ℂ = 0 := by
  let z := covectorBesselDivergence σ hσ (stressFlux S)
  filter_upwards [coeFn_affineBesselLerayCoordinate D z] with ξ hξ
  change ⟪D (affineFrequencyCovector ξ), D (affineBesselLerayCoordinate D z ξ)⟫_ℂ = 0
  rw [hξ, affineBesselLeraySymbol_solenoidal]

theorem norm_affineBesselStressDivergence_apply_le (D : C³ ≃L[ℂ] C³)
    (σ : ℝ) (hσ : 1 ≤ σ) (S : L² ComplexPressureStress) :
    ‖affineBesselStressDivergence D σ hσ S‖ ≤
      (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖ * (3 * (2 * Real.pi))) * ‖S‖ := by
  change ‖affineBesselLerayCoordinate D (covectorBesselDivergence σ hσ (stressFlux S))‖ ≤ _
  have h := (@norm_besselFluxDivergence_le C³ _ _ _ affineVelocityScalarTower σ hσ (stressFlux S)).trans
    (mul_le_mul_of_nonneg_left (norm_stressFlux_apply_le S) (by positivity))
  calc
    _ ≤ (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖) *
        ‖covectorBesselDivergence σ hσ (stressFlux S)‖ :=
      (affineBesselLerayCoordinate D).le_of_opNorm_le (norm_affineBesselLerayCoordinate_le D) _
    _ ≤ (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖) * ((3 * (2 * Real.pi)) * ‖S‖) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 700000 in
/-- Strong convergence of the stresses and both frame maps gives
    strong convergence of the projected divergence in the Bessel coordinate. -/
theorem tendsto_affineBesselStressDivergence_of_frame_and_stress {X : Type*} {l : Filter X}
    {D : X → C³ ≃L[ℂ] C³} {E : C³ ≃L[ℂ] C³} {σ : ℝ} (hσ : 1 ≤ σ)
    (hD : Tendsto (fun x => (D x).toContinuousLinearMap) l (𝓝 E.toContinuousLinearMap))
    (hI : Tendsto (fun x => (D x).symm.toContinuousLinearMap) l (𝓝 E.symm.toContinuousLinearMap))
    {S : X → L² ComplexPressureStress} {T : L² ComplexPressureStress} (hS : Tendsto S l (𝓝 T)) :
    Tendsto (fun x => affineBesselStressDivergence (D x) σ hσ (S x)) l
      (𝓝 (affineBesselStressDivergence E σ hσ T)) := by
  let J (S : L² ComplexPressureStress) := covectorBesselDivergence σ hσ (stressFlux S)
  have hflux : Continuous stressFlux :=
    continuous_pi fun i => ((affineStressColumn i).compLpL 2 (volume : Measure V)).continuous
  have hJ : Continuous J := (covectorBesselDivergence σ hσ).continuous.comp hflux
  have hz : Tendsto (fun x => J (S x)) l (𝓝 (J T)) := (hJ.tendsto T).comp hS
  have hA := tendsto_affineBesselLerayCoordinate hD hI
  let eval (a : (L² C³ →L[ℝ] L² C³) × L² C³) := a.1 a.2
  have he : Continuous eval := continuous_fst.clm_apply continuous_snd
  exact (he.tendsto (affineBesselLerayCoordinate E, J T)).comp
    (hA.prodMk_nhds hz)

/-- The real affine one-form frames give the two complex frame limits
    for the projected stress. -/
theorem tendsto_affineBesselStressDivergence_of_real_frame_and_stress {X : Type*} {l : Filter X}
    {D : X → Space ≃L[ℝ] Space} {E : Space ≃L[ℝ] Space} {σ : ℝ} (hσ : 1 ≤ σ)
    (hD : Tendsto (fun x => (D x).toContinuousLinearMap) l (𝓝 E.toContinuousLinearMap))
    (hI : Tendsto (fun x => (D x).symm.toContinuousLinearMap) l (𝓝 E.symm.toContinuousLinearMap))
    {S : X → L² ComplexPressureStress} {T : L² ComplexPressureStress} (hS : Tendsto S l (𝓝 T)) :
    Tendsto (fun x => affineBesselStressDivergence (affineFrameInverseTranspose (D x)) σ hσ (S x)) l
      (𝓝 (affineBesselStressDivergence (affineFrameInverseTranspose E) σ hσ T)) := by
  let A := complexAffineOperator.comp spatialTranspose
  exact tendsto_affineBesselStressDivergence_of_frame_and_stress hσ
    ((A.continuous.tendsto E.symm.toContinuousLinearMap).comp hI)
    ((A.continuous.tendsto E.toContinuousLinearMap).comp hD) hS

private noncomputable def covectorFrameOfCoefficients
    (A B : C³ →L[ℂ] C³) (hA : Function.LeftInverse B A) (hB : Function.RightInverse B A) :
    C³ ≃L[ℂ] C³ :=
  { toLinearEquiv :=
      { toFun := A
        invFun := B
        left_inv := hA
        right_inv := hB
        map_add' := A.map_add
        map_smul' := A.map_smul }
    continuous_toFun := A.continuous
    continuous_invFun := B.continuous }

set_option maxHeartbeats 650000 in
/-- Compact families of stresses and of invertible frame coefficients
    have a common compact set of projected stresses in negative order. -/
theorem exists_compact_affineBesselStressDivergence_of_compact_families {σ : ℝ} (hσ : 1 ≤ σ)
    {K : Set (L² ComplexPressureStress)} (hK : IsCompact K)
    {G : Set ((C³ →L[ℂ] C³) × (C³ →L[ℂ] C³))} (hG : IsCompact G)
    (hvalid : ∀ a ∈ G, Function.LeftInverse a.2 a.1 ∧ Function.RightInverse a.2 a.1) :
    ∃ C : Set (L² C³), IsCompact C ∧
      ∀ (D : C³ ≃L[ℂ] C³), (D.toContinuousLinearMap, D.symm.toContinuousLinearMap) ∈ G →
      ∀ S ∈ K, affineBesselStressDivergence D σ hσ S ∈ C := by
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let D (g : G) := covectorFrameOfCoefficients g.val.1 g.val.2
    (hvalid _ g.property).1 (hvalid _ g.property).2
  let f (a : G × K) := affineBesselStressDivergence (D a.1) σ hσ a.2.val
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.2
    intro a
    have h₁ : Continuous (fun b : G × K => b.1.val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have h₂ : Continuous (fun b : G × K => b.1.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    have h₃ : Continuous (fun b : G × K => b.2.val) := continuous_subtype_val.comp continuous_snd
    exact tendsto_affineBesselStressDivergence_of_frame_and_stress hσ
      (D := fun b : G × K => D b.1) (E := D a.1)
      (h₁.tendsto a) (h₂.tendsto a) (h₃.tendsto a)
  refine ⟨range f, isCompact_range hf, ?_⟩
  intro E hE S hS
  let g : G := ⟨(E.toContinuousLinearMap, E.symm.toContinuousLinearMap), hE⟩
  have hg : D g = E := ContinuousLinearEquiv.ext (funext fun _ => rfl)
  exact ⟨(g, ⟨S, hS⟩), by change affineBesselStressDivergence (D g) σ hσ S = _; rw [hg]⟩

/-- The three exterior stresses, projected in the affine frame and then
    acted on by the closure operator in negative Sobolev coordinates. -/
theorem exists_affineBessel_exterior_stresses
    (D : C³ ≃L[ℂ] C³) {σ : ℝ} (hσ : 1 ≤ σ) (Q : L² C³ →L[ℝ] L² C³)
    {K : Set V} (hK : IsCompact K) (p : 𝓢(V, ℂ)) (hp : ∀ ξ ∉ K, p ξ = 0)
    (U W : L² C³) {eU eW : ℝ}
    (hU : MemLp (fun ξ => ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 U) ξ) 2 volume)
    (hW : MemLp (fun ξ => ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 W) ξ) 2 volume)
    (htU : (eLpNorm (fun ξ => ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 U) ξ) 2 volume).toReal ≤ eU)
    (htW : (eLpNorm (fun ξ => ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 W) ξ) 2 volume).toReal ≤ eW) :
    let Z := U - W
    let B := Real.sqrt ((volume : Measure V) K).toReal * SchwartzMap.seminorm ℂ 0 0 p
    let C := ‖Q‖ * (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖ * (3 * (2 * Real.pi)))
    ∃ SWZ SZW SZZ : L² ComplexPressureStress,
      (SWZ : V → ComplexPressureStress) =ᵐ[volume] (fun x => velocityPressureStress (W x) (Z x)) ∧
      (SZW : V → ComplexPressureStress) =ᵐ[volume] (fun x => velocityPressureStress (Z x) (W x)) ∧
      (SZZ : V → ComplexPressureStress) =ᵐ[volume] (fun x => velocityPressureStress (Z x) (Z x)) ∧
      ‖Q (affineBesselStressDivergence D σ hσ (SWZ + SZW + SZZ))‖ ≤
        C * ((2 * (B * ‖W‖ + inverseBesselWeightTwoNorm * eW) +
          (B * ‖Z‖ + inverseBesselWeightTwoNorm * (eU + eW))) * ‖Z‖) := by
  intro Z B C
  obtain ⟨SWZ, SZW, SZZ, hWZ, hZW, hZZ, hnWZ, hnZW, hnZZ⟩ :=
    exists_mixed_stresses_of_annular_fourier_tails hK p hp U W hU hW htU htW
  refine ⟨SWZ, SZW, SZZ, hWZ, hZW, hZZ, ?_⟩
  let S := SWZ + SZW + SZZ
  let A := B * ‖W‖ + inverseBesselWeightTwoNorm * eW
  let E := B * ‖Z‖ + inverseBesselWeightTwoNorm * (eU + eW)
  have hS : ‖S‖ ≤ (2 * A + E) * ‖Z‖ := by
    calc
      _ ≤ (‖SWZ‖ + ‖SZW‖) + ‖SZZ‖ :=
        (norm_add_le (SWZ + SZW) SZZ).trans (add_le_add (norm_add_le SWZ SZW) le_rfl)
      _ ≤ (A * ‖Z‖ + A * ‖Z‖) + E * ‖Z‖ := add_le_add (add_le_add hnWZ hnZW) hnZZ
      _ = _ := by ring
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  calc
    ‖Q (affineBesselStressDivergence D σ hσ S)‖ ≤ ‖Q‖ * ‖affineBesselStressDivergence D σ hσ S‖ :=
      Q.le_opNorm _
    _ ≤ C * ‖S‖ := by
      rw [show C = ‖Q‖ * (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖ * (3 * (2 * Real.pi))) from rfl,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_affineBesselStressDivergence_apply_le D σ hσ S) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hC

end NavierStokes
