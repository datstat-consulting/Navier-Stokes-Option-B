import RootAffineStressPressureCoordinate
import RootMixedTimePressureBoundary

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Stress" => Lp ComplexPressureStress 2 vol
local notation "Packet" => Lp C³ 2 vol
local notation "PressurePacket" => Lp ℂ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem norm_sq_stress_eq_sum_columns (S : ComplexPressureStress) :
    ‖S‖ ^ 2 = ∑ j : Fin 3, ‖affineStressColumn j S‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

private theorem affineStressColumn_raise (M : C³ →L[ℂ] C³) (S : ComplexPressureStress) (j : Fin 3) :
    affineStressColumn j (affineStressRaiseFirstIndex M S) = M (affineStressColumn j S) := by
  apply PiLp.ext
  intro i
  exact affineStressRaiseFirstIndex_apply M S i j

/-- The pressure-stress lift costs only the norm of the metric on covectors. -/
theorem norm_affineStressRaiseFirstIndex_le (M : C³ →L[ℂ] C³) :
    ‖affineStressRaiseFirstIndex M‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro S
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [norm_sq_stress_eq_sum_columns, mul_pow, norm_sq_stress_eq_sum_columns, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [affineStressColumn_raise, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm _) 2

private theorem affineStressRaiseFirstIndex_sub (M N : C³ →L[ℂ] C³) :
    affineStressRaiseFirstIndex (M - N) = affineStressRaiseFirstIndex M - affineStressRaiseFirstIndex N := by
  ext1 S
  apply PiLp.ext
  rintro ⟨i, j⟩
  rfl

/-- The same stress lift varies continuously with the spatially constant metric. -/
theorem continuous_affineStressRaiseFirstIndexLp :
    Continuous (fun M : C³ →L[ℂ] C³ => (affineStressRaiseFirstIndex M).compLpL 2 vol) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun M N => ?_
  let A := affineStressRaiseFirstIndex M
  let B := affineStressRaiseFirstIndex N
  have hneg : (-B).compLpL 2 vol = -(B.compLpL 2 vol) := by
    simpa only [neg_one_smul] using ContinuousLinearMap.smul_compLpL (p := 2) (μ := vol) (-1 : ℂ) B
  have hsub : (A - B).compLpL 2 vol = A.compLpL 2 vol - B.compLpL 2 vol := by
    rw [sub_eq_add_neg, ContinuousLinearMap.add_compLpL, hneg, sub_eq_add_neg]
  change dist (A.compLpL 2 vol) (B.compLpL 2 vol) ≤ (↑(1 : NNReal) : ℝ) * dist M N
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hsub]
  change ‖((affineStressRaiseFirstIndex M - affineStressRaiseFirstIndex N).compLpL 2 vol)‖ ≤ _
  rw [← affineStressRaiseFirstIndex_sub]
  exact (affineStressRaiseFirstIndex (M - N)).norm_compLpL_le.trans (norm_affineStressRaiseFirstIndex_le (M - N))

private theorem memLp_and_eLpNorm_affineRaisedStress
    {τ : Measure ℝ} {r : ℝ≥0∞} {L : ℝ} (hL : 0 ≤ L)
    {M : ℝ → C³ →L[ℂ] C³} (hM : AEStronglyMeasurable M τ) (hCap : ∀ᵐ t ∂τ, ‖M t‖ ≤ L)
    {S : ℝ → Stress} (hS : MemLp S r τ) :
    let T (t : ℝ) := (affineStressRaiseFirstIndex (M t)).compLpL 2 vol (S t)
    MemLp T r τ ∧ eLpNorm T r τ ≤ ENNReal.ofReal L * eLpNorm S r τ := by
  intro T
  have hMeas : AEStronglyMeasurable T τ := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((continuous_affineStressRaiseFirstIndexLp.comp_aestronglyMeasurable hM).prodMk hS.aestronglyMeasurable)
  have hNorm : ∀ᵐ t ∂τ, ‖T t‖ ≤ ‖((L : ℂ) • S) t‖ := by
    filter_upwards [hCap] with t ht
    let E := affineStressRaiseFirstIndex (M t)
    have hE : ‖E.compLpL 2 vol‖ ≤ L := E.norm_compLpL_le.trans ((norm_affineStressRaiseFirstIndex_le (M t)).trans ht)
    change ‖E.compLpL 2 vol (S t)‖ ≤ ‖(L : ℂ) • S t‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hL]
    exact (E.compLpL 2 vol).le_of_opNorm_le hE _
  refine ⟨(hS.const_smul (L : ℂ)).mono hMeas hNorm, ?_⟩
  have h := eLpNorm_mono_ae (p := r) hNorm
  rwa [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hL] at h

/-- The scalar pressure of the represented self-convection in one affine frame. -/
noncomputable def rootRecoveredStressPressure (F : Space ≃L[ℝ] Space) {c : ℝ} (hc : 0 < c)
    (hA : ∀ ξ : V, c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2)
    (S : Stress) : PressurePacket :=
  let D := affineFrameInverseTranspose F
  let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
  affinePressureL2 (affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint hc hA
    ((affineStressRaiseFirstIndex M).compLpL 2 vol S)

/-- The scalar pressure of the actual velocity stress keeps its mixed-time
    bound. The raised stress has the same physical representatives as the
    stress formed by the raised velocity in both factors. -/
theorem memLp_and_eLpNorm_rootRecoveredStressPressure
    {τ : Measure ℝ} {r : ℝ≥0∞} {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (F : ℝ → Space ≃L[ℝ] Space) (W : ℝ → Packet) (S : ℝ → Stress)
    (hS : MemLp S r τ) :
    let A (t : ℝ) := (affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint
    let M (t : ℝ) := (affineFrameInverseTranspose (F t)).toContinuousLinearMap.adjoint.comp
      (affineFrameInverseTranspose (F t)).toContinuousLinearMap
    let U (t : ℝ) := (M t).compLpL 2 vol (W t)
    let T (t : ℝ) := (affineStressRaiseFirstIndex (M t)).compLpL 2 vol (S t)
    Measurable A → AEStronglyMeasurable M τ → (∀ᵐ t ∂τ, ‖M t‖ ≤ L) →
    (∀ᵐ t ∂τ, (velocityPressureStressL1 (W t) (U t) : V → ComplexPressureStress) =ᵐ[vol]
      (S t : V → ComplexPressureStress)) →
    ∀ hA : ∀ t ξ, c * ‖ξ‖ ^ 2 ≤ ‖A t ξ‖ ^ 2,
      let P (t : ℝ) := rootRecoveredStressPressure (F t) hc (hA t) (S t)
      MemLp P r τ ∧ eLpNorm P r τ ≤ ENNReal.ofReal c⁻¹ * (ENNReal.ofReal L * eLpNorm S r τ) ∧
      (∀ᵐ t ∂τ, (T t : V → ComplexPressureStress) =ᵐ[vol]
        (velocityPressureStressL1 (U t) (U t) : V → ComplexPressureStress)) := by
  intro A M U T hAm hMm hMCap hRep hA P
  obtain ⟨hT, hTBound⟩ := memLp_and_eLpNorm_affineRaisedStress hL hMm hMCap hS
  obtain ⟨hP, hPBound⟩ := memLp_and_eLpNorm_affinePressureL2_of_moving_frame hc hAm hA hT
  refine ⟨hP, hPBound.trans (mul_le_mul_of_nonneg_left hTBound (zero_le _)), ?_⟩
  exact hRep.mono fun t ht => ae_affineStressRaiseFirstIndex_eq_velocityPressureStressL1 (M t) (W t) (U t) (S t) ht

/-- The actual recovered pressure can be used in the boundary product with
    the same packet path whose stress defines it. -/
theorem integrable_and_integral_rootRecoveredPressureVelocityProduct_le
    {τ : Measure ℝ} [SigmaFinite τ] {q r : ℝ≥0∞} [ENNReal.HolderConjugate q r]
    {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (F : ℝ → Space ≃L[ℝ] Space)
    (W : Velocity) (p : Pressure) (U : ℝ → Packet) (S : ℝ → Stress)
    (hU : MemLp U q τ) (hS : MemLp S r τ) :
    let μ := (volume : Measure Space).prod τ
    let A (t : ℝ) := (affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint
    let M (t : ℝ) := (affineFrameInverseTranspose (F t)).toContinuousLinearMap.adjoint.comp
      (affineFrameInverseTranspose (F t)).toContinuousLinearMap
    Measurable A → AEStronglyMeasurable M τ → (∀ᵐ t ∂τ, ‖M t‖ ≤ L) →
    (∀ᵐ t ∂τ, (velocityPressureStressL1 (U t) ((M t).compLpL 2 vol (U t)) : V → ComplexPressureStress)
      =ᵐ[vol] (S t : V → ComplexPressureStress)) →
    ∀ hA : ∀ t ξ, c * ‖ξ‖ ^ 2 ≤ ‖A t ξ‖ ^ 2,
      let P (t : ℝ) := rootRecoveredStressPressure (F t) hc (hA t) (S t)
      AEStronglyMeasurable W μ → AEStronglyMeasurable p μ →
      (∀ᵐ t ∂τ, ∀ᵐ x ∂vol, U t x = complexAffineVelocity (W (chart x, t))) →
      (∀ᵐ t ∂τ, ∀ᵐ x ∂vol, p (chart x, t) = (P t x).re) →
      let f (z : Spacetime) := ‖W z‖ * |p z|
      Integrable f μ ∧ (∫ z, f z ∂μ) ≤
        (eLpNorm U q τ).toReal * (c⁻¹ * (L * (eLpNorm S r τ).toReal)) := by
  intro μ A M hAm hMm hMCap hSrep hA P hW hp hWrep hPrep f
  obtain ⟨hP, hPBound, _⟩ := memLp_and_eLpNorm_rootRecoveredStressPressure hc hL F U S hS hAm hMm hMCap hSrep hA
  obtain ⟨hInt, hBound⟩ := integrable_and_integral_rootPressureVelocityProduct_le hU hP hW hp hWrep hPrep
  have hFinite : ENNReal.ofReal c⁻¹ * (ENNReal.ofReal L * eLpNorm S r τ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.eLpNorm_lt_top.ne)
  have hReal := ENNReal.toReal_mono hFinite hPBound
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le),
    ENNReal.toReal_ofReal hL] at hReal
  exact ⟨hInt, hBound.trans (mul_le_mul_of_nonneg_left hReal ENNReal.toReal_nonneg)⟩

end NavierStokes
