import AffineBesselLeray

/-!
# Integrable stress and its projected divergence

The Fourier integral of an integrable stress is bounded. One derivative
in order minus three leaves a square-integrable inverse weight in three
dimensions. This gives a bounded divergence map for stresses formed
from two square-integrable velocities.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "L¹" F:max => Lp F 1 vol
local notation "L²" F:max => Lp F 2 vol

section Flux

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private noncomputable def integrableFluxSpectrum (i : Fin 3) (q : L¹ F) (ξ : V) : F :=
  ((annularSobolevWeight (-3) ξ : ℂ) * besselPartialDerivativeSymbol i ξ) • (𝓕 (q : V → F)) ξ

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private theorem integrable_lpOne (q : L¹ F) : Integrable (q : V → F) vol :=
  memLp_one_iff_integrable.mp (Lp.memLp q)

private theorem continuous_frequencyPairing : Continuous (fun z : V × V => innerₗ V z.1 z.2) := by
  simpa only [innerₗ_apply_apply] using
    (continuous_inner : Continuous (fun z : V × V => ⟪z.1, z.2⟫_ℝ))

omit [CompleteSpace F] in
private theorem norm_fourier_lpOne_le (q : L¹ F) (ξ : V) : ‖(𝓕 (q : V → F)) ξ‖ ≤ ‖q‖ := by
  rw [Real.fourier_eq, Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable q)]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))
  change ‖(↑(𝐞 (-⟪x, ξ⟫_ℝ)) : ℂ) • q x‖ = ‖q x‖
  rw [norm_smul, Circle.norm_coe, one_mul]

omit [CompleteSpace F] in
private theorem norm_integrableFluxSpectrum_le (i : Fin 3) (q : L¹ F) (ξ : V) :
    ‖integrableFluxSpectrum i q ξ‖ ≤ ((2 * Real.pi) * ‖q‖) * annularSobolevWeight (-2) ξ := by
  rw [integrableFluxSpectrum, norm_smul]
  calc
    _ ≤ ((2 * Real.pi) * annularSobolevWeight (-2) ξ) * ‖q‖ :=
      mul_le_mul (norm_orderThree_besselPartialDerivativeSymbol_le i ξ) (norm_fourier_lpOne_le q ξ)
        (norm_nonneg _) (mul_nonneg (by positivity) (annularSobolevWeight_pos _ _).le)
    _ = _ := by ring

private theorem memLp_integrableFluxSpectrum (i : Fin 3) (q : L¹ F) :
    MemLp (integrableFluxSpectrum i q) 2 vol := by
  have hf : Continuous (𝓕 (q : V → F)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_frequencyPairing
      (integrable_lpOne q)
  have hd : Continuous (integrableFluxSpectrum i q) :=
    (((Complex.continuous_ofReal.comp (continuous_annularSobolevWeight (-3))).mul
      (continuous_besselPartialDerivativeSymbol i)).smul hf)
  refine (memLp_inverseBesselWeight_two.const_smul ((2 * Real.pi) * ‖q‖)).of_le
    hd.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (annularSobolevWeight_pos _ _).le]
  exact norm_integrableFluxSpectrum_le i q ξ

private theorem norm_toLp_integrableFluxSpectrum_le (i : Fin 3) (q : L¹ F) :
    ‖(memLp_integrableFluxSpectrum i q).toLp (integrableFluxSpectrum i q)‖ ≤
      ((2 * Real.pi) * inverseBesselWeightTwoNorm) * ‖q‖ := by
  let C := (2 * Real.pi) * ‖q‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h : eLpNorm (integrableFluxSpectrum i q) 2 vol ≤ eLpNorm (C • annularSobolevWeight (-2)) 2 vol :=
    eLpNorm_mono_ae (p := 2) (Eventually.of_forall fun ξ => by
    rw [show ‖(C • annularSobolevWeight (-2)) ξ‖ = C * annularSobolevWeight (-2) ξ from
      Real.norm_of_nonneg (mul_nonneg hC (annularSobolevWeight_pos _ _).le)]
    exact norm_integrableFluxSpectrum_le i q ξ)
  have hfin := (memLp_inverseBesselWeight_two.const_smul C).eLpNorm_lt_top.ne
  have hreal := ENNReal.toReal_mono hfin h
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC] at hreal
  rw [Lp.norm_toLp]
  simpa only [C, inverseBesselWeightTwoNorm, mul_right_comm] using hreal

/-- The order-minus-three Fourier coordinate of a derivative of an
    integrable flux. -/
noncomputable def besselFluxDerivativeL1 (i : Fin 3) : L¹ F →L[ℂ] L² F := by
  let L : L¹ F →ₗ[ℂ] L² F :=
    { toFun := fun q => (memLp_integrableFluxSpectrum i q).toLp (integrableFluxSpectrum i q)
      map_add' := by
        intro q r
        have hF : 𝓕 ((q + r : L¹ F) : V → F) = 𝓕 (q : V → F) + 𝓕 (r : V → F) :=
          (funext (Real.fourier_congr_ae (Lp.coeFn_add q r))).trans
            (VectorFourier.fourierIntegral_add Real.continuous_fourierChar continuous_frequencyPairing
              (integrable_lpOne q) (integrable_lpOne r))
        apply Lp.ext
        filter_upwards [(memLp_integrableFluxSpectrum i (q + r)).coeFn_toLp,
          (memLp_integrableFluxSpectrum i q).coeFn_toLp, (memLp_integrableFluxSpectrum i r).coeFn_toLp,
          Lp.coeFn_add ((memLp_integrableFluxSpectrum i q).toLp _) ((memLp_integrableFluxSpectrum i r).toLp _)]
          with ξ hqr hq hr hadd
        rw [hqr, hadd, Pi.add_apply, hq, hr]
        simp only [integrableFluxSpectrum, hF, Pi.add_apply, smul_add]
      map_smul' := by
        intro c q
        have hF : 𝓕 ((c • q : L¹ F) : V → F) = c • 𝓕 (q : V → F) :=
          (funext (Real.fourier_congr_ae (Lp.coeFn_smul c q))).trans
            (VectorFourier.fourierIntegral_const_smul Real.fourierChar vol (innerₗ V) (q : V → F) c)
        apply Lp.ext
        filter_upwards [(memLp_integrableFluxSpectrum i (c • q)).coeFn_toLp,
          (memLp_integrableFluxSpectrum i q).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_integrableFluxSpectrum i q).toLp (integrableFluxSpectrum i q))]
          with ξ hc hq hsmul
        change ((memLp_integrableFluxSpectrum i (c • q)).toLp (integrableFluxSpectrum i (c • q))) ξ =
          (c • (memLp_integrableFluxSpectrum i q).toLp (integrableFluxSpectrum i q)) ξ
        rw [hc, hsmul, Pi.smul_apply, hq]
        simp only [integrableFluxSpectrum, hF, Pi.smul_apply]
        exact smul_comm _ _ _ }
  exact L.mkContinuous ((2 * Real.pi) * inverseBesselWeightTwoNorm) (norm_toLp_integrableFluxSpectrum_le i)

theorem coeFn_besselFluxDerivativeL1 (i : Fin 3) (q : L¹ F) :
    (besselFluxDerivativeL1 i q : V → F) =ᵐ[vol]
      fun ξ => ((annularSobolevWeight (-3) ξ : ℂ) * besselPartialDerivativeSymbol i ξ) •
        (𝓕 (q : V → F)) ξ :=
  (memLp_integrableFluxSpectrum i q).coeFn_toLp

theorem ae_norm_besselFluxDerivativeL1_le (i : Fin 3) (q : L¹ F) :
    ∀ᵐ ξ ∂vol, ‖besselFluxDerivativeL1 i q ξ‖ ≤
      ((2 * Real.pi) * ‖q‖) * annularSobolevWeight (-2) ξ := by
  filter_upwards [(memLp_integrableFluxSpectrum i q).coeFn_toLp] with ξ hξ
  change ‖(memLp_integrableFluxSpectrum i q).toLp (integrableFluxSpectrum i q) ξ‖ ≤ _
  rw [hξ]
  exact norm_integrableFluxSpectrum_le i q ξ

theorem norm_besselFluxDerivativeL1_apply_le (i : Fin 3) (q : L¹ F) :
    ‖besselFluxDerivativeL1 i q‖ ≤ ((2 * Real.pi) * inverseBesselWeightTwoNorm) * ‖q‖ :=
  norm_toLp_integrableFluxSpectrum_le i q

theorem besselFluxDerivativeL1_eq_besselFluxDerivative [IsScalarTower ℝ ℂ F]
    (i : Fin 3) (q : L¹ F) (r : L² F) (hqr : (q : V → F) =ᵐ[vol] (r : V → F)) :
    besselFluxDerivativeL1 i q = besselFluxDerivative 3 (by norm_num) i r := by
  have hF := ae_fourierLp_eq_integral_of_integrable r ((integrable_lpOne q).congr hqr)
  apply Lp.ext
  filter_upwards [(memLp_integrableFluxSpectrum i q).coeFn_toLp,
    coeFn_besselFluxDerivative 3 (by norm_num) i r, hF] with ξ hq hr hξ
  change ((memLp_integrableFluxSpectrum i q).toLp (integrableFluxSpectrum i q)) ξ = _
  rw [hq, hr, hξ, integrableFluxSpectrum, Real.fourier_congr_ae hqr]

end Flux

noncomputable def besselStressDivergenceL1 : L¹ ComplexPressureStress →L[ℂ] L² C³ :=
  ∑ i, (besselFluxDerivativeL1 i).comp ((affineStressColumn i).compLpL 1 vol)

/-- Divergence of the integrable columns followed by the affine Leray
    projection in order minus three. -/
noncomputable def affineBesselStressDivergenceL1 (G : C³ ≃L[ℂ] C³) :
    L¹ ComplexPressureStress →L[ℝ] L² C³ := by
  letI : IsScalarTower ℝ ℂ (L¹ ComplexPressureStress) := IsScalarTower.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ (L² C³) := IsScalarTower.restrictScalars ℝ ℂ _
  exact (affineBesselLerayCoordinate G).comp (besselStressDivergenceL1.restrictScalars ℝ)

theorem affineBesselLerayCoordinate_stressDivergenceL1 (G : C³ ≃L[ℂ] C³)
    (S : L¹ ComplexPressureStress) :
    affineBesselLerayCoordinate G (affineBesselStressDivergenceL1 G S) =
      affineBesselStressDivergenceL1 G S :=
  affineBesselLerayCoordinate_idempotent G (besselStressDivergenceL1 S)

theorem continuous_affineBesselStressDivergenceL1_apply {X : Type*} [TopologicalSpace X]
    {G : X → C³ ≃L[ℂ] C³}
    (hG : Continuous fun t => (G t).toContinuousLinearMap)
    (hGi : Continuous fun t => (G t).symm.toContinuousLinearMap)
    {S : X → L¹ ComplexPressureStress} (hS : Continuous S) :
    Continuous fun t => affineBesselStressDivergenceL1 (G t) (S t) :=
  (continuous_affineBesselLerayCoordinate hG hGi).clm_apply (besselStressDivergenceL1.continuous.comp hS)

theorem affineBesselStressDivergenceL1_eq_of_ae (G : C³ ≃L[ℂ] C³)
    (S : L¹ ComplexPressureStress) (T : L² ComplexPressureStress)
    (h : (S : V → ComplexPressureStress) =ᵐ[vol] (T : V → ComplexPressureStress)) :
    affineBesselStressDivergenceL1 G S = affineBesselStressDivergence G 3 (by norm_num) T := by
  rw [affineBesselStressDivergence_eq_sum]
  change affineBesselLerayCoordinate G
      ((∑ i, (besselFluxDerivativeL1 i).comp ((affineStressColumn i).compLpL 1 vol)) S) =
    affineBesselLerayCoordinate G _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let P := affineStressColumn i
  have hP : ((P.compLpL 1 vol S : L¹ C³) : V → C³) =ᵐ[vol]
      ((P.compLpL 2 vol T : L² C³) : V → C³) := by
    filter_upwards [P.coeFn_compLpL S, P.coeFn_compLpL T, h] with ξ hS hT hξ
    exact hS.trans ((congrArg P hξ).trans hT.symm)
  exact @besselFluxDerivativeL1_eq_besselFluxDerivative C³ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) i _ _ hP

theorem norm_affineBesselStressDivergenceL1_apply_le (G : C³ ≃L[ℂ] C³) (S : L¹ ComplexPressureStress) :
    ‖affineBesselStressDivergenceL1 G S‖ ≤
      (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ *
        (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm))) * ‖S‖ := by
  let T (i : Fin 3) := besselFluxDerivativeL1 i ((affineStressColumn i).compLpL 1 vol S)
  let C := (2 * Real.pi) * inverseBesselWeightTwoNorm
  have hC : 0 ≤ C := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  let K := ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hT (i : Fin 3) : ‖T i‖ ≤ C * ‖S‖ := by
    let P := (affineStressColumn i).compLpL 1 vol
    have hP : ‖P‖ ≤ 1 := (affineStressColumn i).norm_compLpL_le.trans (norm_affineStressColumn_le i)
    exact (norm_besselFluxDerivativeL1_apply_le i (P S)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using P.le_of_opNorm_le hP S) hC)
  have hsum : ‖∑ i, T i‖ ≤ 3 * (C * ‖S‖) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hT i).trans_eq ?_)
    simp
  change ‖affineBesselLerayCoordinate G
    ((∑ i, (besselFluxDerivativeL1 i).comp ((affineStressColumn i).compLpL 1 vol)) S)‖ ≤ _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  change ‖affineBesselLerayCoordinate G (∑ i, T i)‖ ≤ (K * (3 * C)) * ‖S‖
  calc
    _ ≤ K * ‖∑ i, T i‖ := (affineBesselLerayCoordinate G).le_of_opNorm_le
      (norm_affineBesselLerayCoordinate_le G) _
    _ ≤ K * (3 * (C * ‖S‖)) := mul_le_mul_of_nonneg_left hsum hK
    _ = _ := by ring

end NavierStokes
