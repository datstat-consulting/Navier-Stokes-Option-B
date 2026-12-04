import RootPressureFreeStressSource
import RootRecoveredStressPressureTime
import RootAffinePressureMetric

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 1700000 in
/-- The pressure in the signed energy balance has a mixed-time bound
    depending on the actual velocity energy and radial dissipation. The
    Fourier band is used for the representatives and does not enter the bound. -/
theorem memLp_and_eLpNorm_rootRecoveredPressure_of_radialGradient
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : Set V} (hK : IsCompact K) (W : ℝ → Packet) (hW : AEStronglyMeasurable W μ)
    (hBand : ∀ t, W t ∈ packetFourierBand K)
    {E B : ℝ} (hE : 0 ≤ E) (hEnergy : ∀ᵐ t ∂μ, ‖W t‖ ≤ E)
    (hInt : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2) μ)
    (hGrad : (∫ t, (∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2) ∂μ) ≤ B)
    (F : ℝ → Space ≃L[ℝ] Space) (hFi : Continuous (fun t => (F t).symm.toContinuousLinearMap))
    {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (S : ℝ → Stress) :
    let D (t : ℝ) := (affineFrameInverseTranspose (F t)).toContinuousLinearMap
    let M (t : ℝ) := (D t).adjoint.comp (D t)
    let U := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) * Real.sqrt (3 * B)
    (∀ᵐ t ∂μ, ‖M t‖ ≤ L) →
    (∀ᵐ t ∂μ, (velocityPressureStressL1 (W t) ((M t).compLpL 2 vol (W t)) : V → ComplexPressureStress)
      =ᵐ[vol] (S t : V → ComplexPressureStress)) →
    ∀ hEll : ∀ t ξ, c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2,
      let P (t : ℝ) := rootRecoveredStressPressure (F t) hc (hEll t) (S t)
      MemLp P (4 / 3) μ ∧
      (eLpNorm P (4 / 3) μ).toReal ≤ c⁻¹ * (L * (L * (Real.sqrt (E * U) * U))) := by
  intro D M U hCap hRep hEll P
  have hSharp : Continuous (fun t => affineSharp (F t)) :=
    hFi.clm_comp (spatialTranspose.continuous.comp hFi)
  have hM : Continuous M := (complexAffineOperator.continuous.comp hSharp).congr
    (fun t => (affineFramePressureMetric_eq_complexAffineOperator (F t)).symm)
  have hA : Continuous fun t => (affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint := by
    change Continuous (fun t => (chart.symm.toContinuousLinearMap.comp
      ((F t).symm.toContinuousLinearMap.comp chart.toContinuousLinearMap)).adjoint)
    exact ContinuousLinearMap.adjoint.continuous.comp (continuous_const.clm_comp (hFi.clm_comp continuous_const))
  let idFrame := ContinuousLinearEquiv.refl ℂ C³
  have hNorm : ‖idFrame.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hId : ‖idFrame.symm.toContinuousLinearMap‖ * ‖idFrame.toContinuousLinearMap‖ ≤ 1 := by
    simpa only [one_mul] using (mul_le_mul hNorm hNorm (norm_nonneg _) zero_le_one)
  obtain ⟨T, hTrep, _, hT, _, _, hTcap, _⟩ := exists_rootPressureFreeStress_source_coordinates
    W hW hK hBand hE hEnergy hInt hGrad M hM.aestronglyMeasurable hL zero_le_one hCap
    (fun _ => idFrame) continuous_const continuous_const (Eventually.of_forall fun _ => hId)
    (s := 1) le_rfl (fun _ _ => 0) measurable_const (fun _ _ => by simp)
  have hST : S =ᵐ[μ] T := hRep.mono fun t ht => Lp.ext (ht.symm.trans (hTrep t))
  have hS : MemLp S (4 / 3) μ := hT.ae_eq hST.symm
  obtain ⟨hP, hPbound, _⟩ := memLp_and_eLpNorm_rootRecoveredStressPressure hc hL F W S hS
    hA.measurable hM.aestronglyMeasurable hCap hRep hEll
  refine ⟨hP, ?_⟩
  have hTop : ENNReal.ofReal c⁻¹ * (ENNReal.ofReal L * eLpNorm S (4 / 3) μ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.eLpNorm_ne_top)
  calc
    (eLpNorm P (4 / 3) μ).toReal ≤
        (ENNReal.ofReal c⁻¹ * (ENNReal.ofReal L * eLpNorm S (4 / 3) μ)).toReal :=
      ENNReal.toReal_mono hTop hPbound
    _ ≤ _ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le),
        ENNReal.toReal_ofReal hL, eLpNorm_congr_ae hST]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTcap hL) (inv_nonneg.mpr hc.le)

#print axioms memLp_and_eLpNorm_rootRecoveredPressure_of_radialGradient

end NavierStokes
