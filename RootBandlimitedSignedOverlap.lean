import RootBandlimitedOverlapDiffusion
import RootOverlapStressDivergence
import RootSignedOverlapMomentum

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 1400000 in
/-- A single signed order-minus-`s` residual represents the derivative,
    physical diffusion, and projected self-convection discrepancy of
    the enlarged mask versus the predecessor plus isolated child. -/
theorem exists_rootBandlimitedSignedOverlap_time_bound
    {μ : Measure ℝ} [IsFiniteMeasure μ] {K : Set V} (hK : IsCompact K)
    (J : Set ℝ) (U W : ℝ → Packet) (hU : AEStronglyMeasurable U μ) (hW : AEStronglyMeasurable W μ)
    (hWband : ∀ᵐ t ∂μ, W t ∈ packetFourierBand K)
    (hZband : ∀ᵐ t ∂μ, U t - W t ∈ packetFourierBand K)
    {A BW BZ : ℝ} (hA : 0 ≤ A) (hsmall : ∀ᵐ t ∂μ, ‖U t - W t‖ ≤ A)
    (hWi : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2) μ)
    (hZi : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (U t - W t) ξ‖ ^ 2) μ)
    (hWB : (∫ t, (∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2) ∂μ) ≤ BW)
    (hZB : (∫ t, (∫ ξ, ‖radialFourierGradient (U t - W t) ξ‖ ^ 2) ∂μ) ≤ BZ)
    {s ν D M L : ℝ} (hs : 3 / 2 ≤ s) (hν : 0 ≤ ν) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (F : ℝ → V ≃L[ℝ] V) (hFa : ∀ᵐ t ∂μ, ‖(F t).symm.toContinuousLinearMap‖ ≤ D)
    (hFc : Continuous fun t => (F t).symm.toContinuousLinearMap)
    (gInv : ℝ → C³ →L[ℂ] C³) (hg : AEStronglyMeasurable gInv μ)
    (hmetric : ∀ᵐ t ∂μ, ‖gInv t‖ ≤ M) (G : ℝ → C³ ≃L[ℂ] C³)
    (hG : Continuous (fun t => (G t).toContinuousLinearMap))
    (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    (hframe : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ L) :
    let Z (t : ℝ) := U t - W t
    let d (t : ℝ) := derivWithin Z J t
    let T (t : ℝ) := negativeBesselSnapshot s (by linarith) (d t)
    let C : ℝ := SNormLESNormFDerivOfEqConst C³ vol 2
    let Wcap := C * Real.sqrt (3 * BW)
    let Zcap := C * Real.sqrt (3 * BZ)
    let diffusionCap := ((2 * Real.pi) ^ 2 * (3 * D ^ 2)) *
      Real.sqrt (A * Real.sqrt ((μ univ).toReal * A ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * BZ)) *
      (μ univ).toReal ^ (1 / 2 : ℝ)
    let stressCap := (L * (3 * (2 * Real.pi))) * (M * (Real.sqrt (A * Zcap) * (2 * Wcap + Zcap)))
    ∀ hT : MemLp T (4 / 3) μ,
      ∃ (Q₂ : Packet →L[ℝ] Packet) (Snew Sold : ℝ → Stress),
        (∀ᵐ t ∂μ, RepresentsFourierSobolev 2 (Z t) (Q₂ (Z t))) ∧
        (∀ᵐ t ∂μ, (velocityPressureStressL1 (U t) ((gInv t).compLpL 2 vol (U t)) : V → ComplexPressureStress)
          =ᵐ[vol] (Snew t : V → ComplexPressureStress)) ∧
        (∀ᵐ t ∂μ, (velocityPressureStressL1 (W t) ((gInv t).compLpL 2 vol (W t)) : V → ComplexPressureStress)
          =ᵐ[vol] (Sold t : V → ComplexPressureStress)) ∧
        let R (t : ℝ) := negativeBesselSnapshot s (by linarith)
            (d t - ν • affinePhysicalMetricDiffusion (F t) (Q₂ (Z t))) +
          (affineBesselStressDivergence (G t) s (by linarith) (Snew t) -
            affineBesselStressDivergence (G t) s (by linarith) (Sold t))
        ∃ hR : MemLp R (4 / 3) μ,
          ‖hR.toLp R‖ ≤ ‖hT.toLp T‖ + ν * diffusionCap + stressCap := by
  intro Z d T C Wcap Zcap diffusionCap stressCap hT
  have hs₁ : 1 ≤ s := by linarith
  obtain ⟨Q₁, Q₂, h₁, h₂, _, hV, hVbound⟩ :=
    exists_rootBandlimitedOverlapDiffusion_time_bound hK hs hA Z (hU.sub hW) hZband hsmall hZi hZB F hFa hFc
  obtain ⟨Snew, Sold, hnew, hold, hQ, hQbound⟩ :=
    exists_rootOverlapStressDivergence_time_bound hK W U hW hU hWband hZband hA hsmall
      hWi hZi hWB hZB gInv hg hM hL hs₁ hmetric G hG hGi hframe
  obtain ⟨hR, _, hRbound⟩ := exists_memLp_rootSignedOverlapMomentum hs₁ hν U W
    (fun t => Q₁ (Z t)) (fun t => Q₂ (Z t)) J F G Snew Sold h₁ h₂ hT hV hQ
  refine ⟨Q₂, Snew, Sold, h₂, hnew, hold, hR, hRbound.trans ?_⟩
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hVbound hν)) hQbound

end NavierStokes
