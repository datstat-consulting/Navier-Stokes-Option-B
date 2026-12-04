import RootAffineStressPressureSplit
import RootForceFourierMultiplier
import AffineLerayTransport

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Stress" => Lp ComplexPressureStress 2 vol
local notation "Packet" => Lp C³ 2 vol

private theorem ae_packet_sum (I : Finset (Fin 3)) (f : Fin 3 → Packet) :
    ((∑ i ∈ I, f i : Packet) : V → C³) =ᵐ[vol] fun ξ => ∑ i ∈ I, f i ξ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (μ := vol) (p := 2) (E := C³))
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [ih, Lp.coeFn_add (f i) (∑ j ∈ I, f j)] with ξ hξ hsum
    simpa only [Finset.sum_insert hi, Pi.add_apply, hξ] using hsum

/-- The existing projected stress coordinate is the Bessel weight applied
    after Leray projection of the physical divergence symbol. -/
theorem ae_affineBesselStressDivergence_eq_weighted_symbol
    (D : C³ ≃L[ℂ] C³) {s : ℝ} (hs : 1 ≤ s) (S : Stress) :
    ∀ᵐ ξ ∂vol, affineBesselStressDivergence D s hs S ξ =
      (annularSobolevWeight (-s) ξ : ℂ) •
        affineBesselLeraySymbol D ξ (rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ)) := by
  let q (i : Fin 3) := (affineStressColumn i).compLpL 2 vol S
  let d (i : Fin 3) := @besselFluxDerivative C³ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) s hs i (q i)
  have hq (i : Fin 3) : ∀ᵐ ξ ∂vol, (𝓕 (q i) : Packet) ξ = affineStressColumn i ((𝓕 S : Stress) ξ) := by
    rw [show (𝓕 (q i) : Packet) = (affineStressColumn i).compLpL 2 vol (𝓕 S : Stress) from
      fourier_compLpL (affineStressColumn i) S]
    exact (affineStressColumn i).coeFn_compLpL (𝓕 S : Stress)
  have hterms : ∀ᵐ ξ ∂vol, ∀ i, d i ξ =
      ((annularSobolevWeight (-s) ξ : ℂ) * besselPartialDerivativeSymbol i ξ) •
        affineStressColumn i ((𝓕 S : Stress) ξ) := ae_all_iff.mpr fun i => by
    filter_upwards [@coeFn_besselFluxDerivative C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) s hs i (q i),
      hq i] with ξ hd hqξ
    exact hd.trans (congrArg _ hqξ)
  rw [affineBesselStressDivergence_eq_sum]
  change ∀ᵐ ξ ∂vol, affineBesselLerayCoordinate D (∑ i, d i) ξ = _
  filter_upwards [coeFn_affineBesselLerayCoordinate D (∑ i, d i), ae_packet_sum Finset.univ d,
    hterms] with ξ hP hSum hTerm
  rw [hP, hSum, ← map_smul]
  congr 1
  rw [rootStressDivergenceSymbol, smul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hcoord : ⟪ξ, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ = ξ i :=
    (real_inner_comm _ _).trans (((EuclideanSpace.basisFun (Fin 3) ℝ).repr_apply_apply ξ i).symm.trans
      (EuclideanSpace.basisFun_repr (Fin 3) ℝ ξ i))
  rw [hTerm i, besselPartialDerivativeSymbol, hcoord, smul_smul]
  congr 1
  change (annularSobolevWeight (-s) ξ : ℂ) * ((2 * Real.pi * Complex.I) * (ξ i : ℂ)) =
    ((annularSobolevWeight (-s) ξ : ℂ) * (2 * Real.pi * Complex.I)) * (ξ i : ℂ)
  exact (mul_assoc _ _ _).symm

private theorem norm_affineFrequencyCovector_eq (x : V) : ‖affineFrequencyCovector x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun a : ℝ => a ^ 2) (Complex.norm_real (x i))

/-- In the actual root frame, any bounded output symbol selects the same
    pressure correction from the velocity stress. This includes low symbols
    whose support contains zero. The right side is the projected stress
    already used in the signed convection ledger. -/
theorem ae_rootProjectedStressDivergence_eq_raisedPressure
    (F : Space ≃L[ℝ] Space) {c : ℝ} (hc : 0 < c)
    (hA : ∀ ξ : V, c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2)
    {s : ℝ} (hs : 1 ≤ s) (S : Stress) (m : V → ℝ) (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ 1) :
    let D := affineFrameInverseTranspose F
    let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
    let p := affinePressureL2 (affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint hc hA
      ((affineStressRaiseFirstIndex M).compLpL 2 vol S)
    ∀ᵐ ξ ∂vol, rootVectorFrequencyMultiplier m hm hb (affineBesselStressDivergence D s hs S) ξ =
      (m ξ : ℂ) • ((annularSobolevWeight (-s) ξ : ℂ) •
        (rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ) +
          ((2 * Real.pi * Complex.I) * (𝓕 p : Lp ℂ 2 vol) ξ) • affineFrequencyCovector ξ)) := by
  intro D M p
  let A := (affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint
  have hNorm (ξ : V) : ‖D (affineFrequencyCovector ξ)‖ = ‖A ξ‖ := by
    rw [show D (affineFrequencyCovector ξ) = affineFrequencyCovector (A ξ) from
      affineFrameInverseTranspose_frequency F ξ, norm_affineFrequencyCovector_eq]
  filter_upwards [coeFn_rootVectorFrequencyMultiplier hm hb (affineBesselStressDivergence D s hs S),
    ae_affineBesselStressDivergence_eq_weighted_symbol D hs S,
    ae_affineStressDivergence_add_pressure_eq_projected D A hc hA hNorm S] with ξ hmξ hdξ hpξ
  rw [hmξ, hdξ, hpξ]

/-- The retained self-convection stress yields the exact projected force
    and the scalar pressure of the same velocity. -/
theorem rootProjectedSelfConvection_pressure_of_stress
    (F : Space ≃L[ℝ] Space) {c : ℝ} (hc : 0 < c)
    (hA : ∀ ξ : V, c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2)
    {s : ℝ} (hs : 1 ≤ s) (W : Packet) (S : Stress) (m : V → ℝ) (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ 1) :
    let D := affineFrameInverseTranspose F
    let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
    let U := M.compLpL 2 vol W
    let T := (affineStressRaiseFirstIndex M).compLpL 2 vol S
    let p := affinePressureL2 (affineEuclideanFrame F).symm.toContinuousLinearMap.adjoint hc hA T
    ((velocityPressureStressL1 W U : V → ComplexPressureStress) =ᵐ[vol] (S : V → ComplexPressureStress)) →
    (T : V → ComplexPressureStress) =ᵐ[vol] (velocityPressureStressL1 U U : V → ComplexPressureStress) ∧
    ∀ᵐ ξ ∂vol, rootVectorFrequencyMultiplier m hm hb (affineBesselStressDivergence D s hs S) ξ =
      (m ξ : ℂ) • ((annularSobolevWeight (-s) ξ : ℂ) •
        (rootStressDivergenceSymbol ξ ((𝓕 S : Stress) ξ) +
          ((2 * Real.pi * Complex.I) * (𝓕 p : Lp ℂ 2 vol) ξ) • affineFrequencyCovector ξ)) := by
  intro D M U T p hS
  exact ⟨ae_affineStressRaiseFirstIndex_eq_velocityPressureStressL1 M W U S hS,
    ae_rootProjectedStressDivergence_eq_raisedPressure F hc hA hs S m hm hb⟩

end NavierStokes
