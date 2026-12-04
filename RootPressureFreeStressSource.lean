import RootBandlimitedLpSixTime
import RootBandlimitedLpThreeTime
import RootChannelMovingMaskMeasurability
import RootForceFourierMultiplier
import RootTerminalStressDivergence
import RootVelocityStressLp

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2
local notation "StressOne" => Lp ComplexPressureStress 1 vol
local notation "StressTwo" => Lp ComplexPressureStress 2 vol
local notation "LpSix" => Lp C³ 6 vol

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩
noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem exists_memLp_two_raisedVelocitySix
    {μ : Measure ℝ} (A : ℝ → C³ →L[ℂ] C³) (hA : AEStronglyMeasurable A μ)
    (v : ℝ → LpSix) (hv : MemLp v 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (hcap : ∀ᵐ t ∂μ, ‖A t‖ ≤ M) :
    let w (t : ℝ) := (A t).compLpL 6 vol (v t)
    ∃ hw : MemLp w 2 μ, ‖hw.toLp w‖ ≤ M * ‖hv.toLp v‖ := by
  intro w
  have hm : AEStronglyMeasurable w μ :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((continuous_rootVelocitySixCoefficient.comp_aestronglyMeasurable hA).prodMk hv.aestronglyMeasurable)
  let a := M • (fun t => ‖v t‖)
  have ha : MemLp a 2 μ := hv.norm.const_smul M
  have hpoint : ∀ᵐ t ∂μ, ‖w t‖ ≤ ‖a t‖ := by
    filter_upwards [hcap] with t ht
    have hAv : ‖(A t).compLpL 6 vol (v t)‖ ≤ ‖A t‖ * ‖v t‖ :=
      ((A t).compLpL 6 vol).le_of_opNorm_le (A t).norm_compLpL_le (v t)
    calc
      _ ≤ M * ‖v t‖ := hAv.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
      _ = ‖a t‖ := (Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _))).symm
  have hw := ha.of_le hm hpoint
  refine ⟨hw, ?_⟩
  calc
    ‖hw.toLp w‖ ≤ (eLpNorm a 2 μ).toReal := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono ha.eLpNorm_lt_top.ne (eLpNorm_mono_ae hpoint)
    _ = _ := by
      dsimp only [a]
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hM, eLpNorm_norm, Lp.norm_toLp]

private theorem exists_memLp_fourThirds_of_ae_cap
    {H : Type*} [NormedAddCommGroup H] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {S : ℝ → H} (hS : AEStronglyMeasurable S μ) {M : ℝ} (hM : 0 ≤ M)
    (hpoint : ∀ᵐ t ∂μ, ‖S t‖ ≤ M) :
    ∃ h : MemLp S (4 / 3) μ, ‖h.toLp S‖ ≤ M * (μ univ).toReal ^ (3 / 4 : ℝ) := by
  have h : MemLp S (4 / 3) μ := MemLp.of_bound hS M hpoint
  have hbound := eLpNorm_le_of_ae_bound (p := (4 / 3 : ℝ≥0∞)) hpoint
  have hpow : ((4 / 3 : ℝ≥0∞).toReal)⁻¹ = (3 / 4 : ℝ) := by norm_num [ENNReal.toReal_div]
  rw [hpow] at hbound
  have hfinite := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (measure_ne_top μ univ))
      (ENNReal.ofReal_ne_top (r := M))
  refine ⟨h, ?_⟩
  rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM, mul_comm] using
    ENNReal.toReal_mono hfinite hbound

private theorem aestronglyMeasurable_rootMovingFrequencyMultiplier
    {μ : Measure ℝ} (p : ℝ → V → ℝ) (hp : Measurable (Function.uncurry p))
    (hm : ∀ t, Measurable (p t)) (hb : ∀ t ξ, |p t ξ| ≤ 1)
    (u : ℝ → Packet) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t => rootVectorFrequencyMultiplier (p t) (hm t) (hb t) (u t)) μ := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let P := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Signal)
  let v := hu.mk u
  let F (t : ℝ) (i : Fin 3) := realL2Multiplier (p t) (hm t) (hb t) (C (v t) i)
  letI : MeasurableSpace.CountablyGenerated V := BorelSpace.countablyGenerated
  letI : IsSeparable vol := isSeparable_of_sigmaFinite vol
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  letI : SecondCountableTopology Signal := Lp.SecondCountableTopology
  letI : MeasurableSpace Signal := borel Signal
  letI : BorelSpace Signal := ⟨rfl⟩
  have hF (i : Fin 3) : StronglyMeasurable (fun t => F t i) :=
    stronglyMeasurable_realL2Multiplier_apply_of_joint_mask (ν := vol) p hp hm hb
      ((((continuous_apply i).comp P.continuous).comp C.continuous).comp_stronglyMeasurable
        hu.stronglyMeasurable_mk)
  have hFjoint : Measurable F := measurable_pi_lambda _ fun i => (hF i).measurable
  have hStrong : StronglyMeasurable
      (fun t => rootVectorFrequencyMultiplier (p t) (hm t) (hb t) (v t)) :=
    (C.symm.continuous.comp P.symm.continuous).comp_stronglyMeasurable hFjoint.stronglyMeasurable
  exact hStrong.aestronglyMeasurable.congr (hu.ae_eq_mk.symm.mono fun t ht =>
    congrArg (rootVectorFrequencyMultiplier (p t) (hm t) (hb t)) ht)

set_option maxHeartbeats 550000 in
private theorem rootMovingFrequencyStressDivergence_time_bound
    {μ : Measure ℝ} {s L : ℝ} (hs : 1 ≤ s) (hL : 0 ≤ L)
    (G : ℝ → C³ ≃L[ℂ] C³)
    (hG : Continuous (fun t => (G t).toContinuousLinearMap))
    (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    (hframe : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ L)
    (T : ℝ → StressTwo) (hT : MemLp T (4 / 3) μ)
    (p : ℝ → V → ℝ) (hp : Measurable (Function.uncurry p))
    (hpSlice : ∀ t, Measurable (p t)) (hb : ∀ t ξ, |p t ξ| ≤ 1) :
    let z (t : ℝ) := rootVectorFrequencyMultiplier (p t) (hpSlice t) (hb t)
      (affineBesselStressDivergence (G t) s hs (T t))
    MemLp z (4 / 3) μ ∧ (eLpNorm z (4 / 3) μ).toReal ≤
      (L * (3 * (2 * Real.pi))) * ‖hT.toLp T‖ := by
  intro z
  let D (t : ℝ) := affineBesselStressDivergence (G t) s hs (T t)
  let F (v : ℝ × StressTwo) := affineBesselStressDivergence (G v.1) s hs v.2
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.2
    intro v
    exact tendsto_affineBesselStressDivergence_of_frame_and_stress hs
      (D := fun x : ℝ × StressTwo => G x.1) (E := G v.1)
      ((hG.comp continuous_fst).continuousAt) ((hGi.comp continuous_fst).continuousAt)
      continuous_snd.continuousAt
  have hId : AEStronglyMeasurable (fun t : ℝ => t) μ := continuous_id.aestronglyMeasurable
  have hPath : AEStronglyMeasurable (fun t : ℝ => (t, T t)) μ := hId.prodMk hT.aestronglyMeasurable
  have hComp : AEStronglyMeasurable (F ∘ fun t : ℝ => (t, T t)) μ :=
    hF.comp_aestronglyMeasurable hPath
  have hDm : AEStronglyMeasurable D μ := hComp
  obtain ⟨hD, hDcap⟩ := exists_memLp_affineBesselStressDivergence_time_norm_le hs hL G T hT hframe hDm
  have hZm : AEStronglyMeasurable z μ := aestronglyMeasurable_rootMovingFrequencyMultiplier p hp hpSlice hb D hDm
  have hZD : ∀ᵐ t ∂μ, ‖z t‖ ≤ ‖D t‖ := Eventually.of_forall fun t =>
    Lp.norm_le_norm_of_ae_le (ae_norm_rootVectorFrequencyMultiplier_le (hpSlice t) (hb t) (D t))
  refine ⟨hD.of_le hZm hZD, ?_⟩
  calc
    _ ≤ (eLpNorm D (4 / 3) μ).toReal := ENNReal.toReal_mono hD.eLpNorm_lt_top.ne (eLpNorm_mono_ae hZD)
    _ ≤ _ := by simpa only [Lp.norm_toLp] using hDcap

set_option maxHeartbeats 1600000 in
/-- The energy and radial dissipation of a compactly banded velocity
    yield the two source bounds for its exact pressure-free stress.
    The symbol acts on the actual projected divergence in order `-s`.
    The Fourier band enters the representatives, while the norm bound
    uses the energy and dissipation alone. -/
theorem exists_rootPressureFreeStress_source_coordinates
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (W : ℝ → Packet) (hW : AEStronglyMeasurable W μ)
    {K : Set V} (hK : IsCompact K) (hband : ∀ t, W t ∈ packetFourierBand K)
    {E B : ℝ} (hE : 0 ≤ E) (hEnergy : ∀ᵐ t ∂μ, ‖W t‖ ≤ E)
    (hGradInt : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2) μ)
    (hGrad : (∫ t, (∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2) ∂μ) ≤ B)
    (gInv : ℝ → C³ →L[ℂ] C³) (hInv : AEStronglyMeasurable gInv μ)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hmetric : ∀ᵐ t ∂μ, ‖gInv t‖ ≤ M)
    (G : ℝ → C³ ≃L[ℂ] C³)
    (hG : Continuous (fun t => (G t).toContinuousLinearMap))
    (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    (hframe : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ L)
    {s : ℝ} (hs : 1 ≤ s) (p : ℝ → V → ℝ) (hp : Measurable (Function.uncurry p))
    (hb : ∀ t ξ, |p t ξ| ≤ 1) :
    let hpSlice (t : ℝ) : Measurable (p t) := hp.comp (measurable_const.prodMk measurable_id)
    let S (t : ℝ) := velocityPressureStressL1 (W t) ((gInv t).compLpL 2 vol (W t))
    let U := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) * Real.sqrt (3 * B)
    let StressCap := M * (Real.sqrt (E * U) * U)
    ∃ T : ℝ → StressTwo,
      (∀ t, (S t : V → ComplexPressureStress) =ᵐ[vol] (T t : V → ComplexPressureStress)) ∧
      let z (t : ℝ) := rootVectorFrequencyMultiplier (p t) (hpSlice t) (hb t)
        (affineBesselStressDivergence (G t) s hs (T t))
      MemLp S (4 / 3) μ ∧ MemLp T (4 / 3) μ ∧ MemLp z (4 / 3) μ ∧
        (eLpNorm S (4 / 3) μ).toReal ≤ M * E ^ 2 * (μ univ).toReal ^ (3 / 4 : ℝ) ∧
        (eLpNorm T (4 / 3) μ).toReal ≤ StressCap ∧
        (eLpNorm z (4 / 3) μ).toReal ≤ (L * (3 * (2 * Real.pi))) * StressCap := by
  intro hpSlice S U StressCap
  let Bnd := packetFourierBand K
  letI : CompleteSpace Bnd := packetFourierBand_completeSpace hK.isClosed.measurableSet
  let P := Bnd.starProjection
  let v (t : ℝ) : Bnd := ⟨P (W t), Bnd.starProjection_apply_mem (W t)⟩
  have hv : AEStronglyMeasurable v μ :=
    (P.continuous.subtype_mk (fun x => Bnd.starProjection_apply_mem x)).comp_aestronglyMeasurable hW
  have hSame (t : ℝ) : (v t : Packet) = W t := (Submodule.starProjection_eq_self_iff).2 (hband t)
  have hGradEq : (fun t => ∫ ξ, ‖radialFourierGradient (v t : Packet) ξ‖ ^ 2) =
      (fun t => ∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2) := by
    funext t
    rw [hSame t]
  obtain ⟨u₆, h₆rep, h₆, h₆cap⟩ := exists_memLp_two_lpSix_of_radialGradient_budget hK v hv (B := B)
    (by simpa only [hGradEq] using hGradInt) (by simpa only [hGradEq] using hGrad)
  obtain ⟨A₃, hA₃, h₃rep⟩ := exists_continuous_packetFourierBand_toLpThree hK
  let u₃ (t : ℝ) := A₃ (v t)
  have h₃W (t : ℝ) : (W t : V → C³) =ᵐ[vol] (u₃ t : V → C³) := by
    rw [← hSame t]
    exact (h₃rep (v t)).symm
  have h₆W (t : ℝ) : (W t : V → C³) =ᵐ[vol] (u₆ t : V → C³) := by
    rw [← hSame t]
    exact (h₆rep t).symm
  obtain ⟨h₃, h₃cap⟩ := exists_memLp_four_of_same_slice_two_six W u₃ u₆
    (hA₃.comp_aestronglyMeasurable hv) h₆ (Eventually.of_forall h₃W)
    (Eventually.of_forall fun t => (h₃W t).symm.trans (h₆W t)) hE hEnergy
  let uRaised (t : ℝ) := (gInv t).compLpL 6 vol (u₆ t)
  obtain ⟨hRaised, hRaisedCap⟩ := exists_memLp_two_raisedVelocitySix gInv hInv u₆ h₆ hM hmetric
  let T (t : ℝ) := rootVelocityStressL2 (u₃ t) (uRaised t)
  have hST (t : ℝ) : (S t : V → ComplexPressureStress) =ᵐ[vol] (T t : V → ComplexPressureStress) :=
    ae_velocityPressureStressL1_eq_rootVelocityStressL2 (gInv t) (W t) (u₃ t) (u₆ t) (h₃W t) (h₆W t)
  obtain ⟨hT, hTcap⟩ := exists_memLp_rootVelocityStressL2_fourThirds u₃ uRaised h₃ hRaised
  have hTbound : ‖hT.toLp T‖ ≤ StressCap := by
    have h₃max : ‖h₃.toLp u₃‖ ≤ Real.sqrt (E * U) :=
      Real.le_sqrt_of_sq_le (h₃cap.trans (mul_le_mul_of_nonneg_left h₆cap hE))
    have hRaisedMax : ‖hRaised.toLp uRaised‖ ≤ M * U :=
      hRaisedCap.trans (mul_le_mul_of_nonneg_left h₆cap hM)
    refine hTcap.trans ((mul_le_mul h₃max hRaisedMax (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    dsimp only [StressCap]
    ring
  have hWraise : AEStronglyMeasurable (fun t => (gInv t).compLpL 2 vol (W t)) μ :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((continuous_affineCoefficientLpLift.comp_aestronglyMeasurable hInv).prodMk hW)
  have hSmeas : AEStronglyMeasurable S μ :=
    continuous_velocityPressureStressL1.comp_aestronglyMeasurable (hW.prodMk hWraise)
  have hSp : ∀ᵐ t ∂μ, ‖S t‖ ≤ M * E ^ 2 := by
    filter_upwards [hEnergy, hmetric] with t htE htM
    have hR := ((gInv t).compLpL 2 vol).le_of_opNorm_le (gInv t).norm_compLpL_le (W t)
    calc
      _ ≤ ‖W t‖ * ‖(gInv t).compLpL 2 vol (W t)‖ := norm_velocityPressureStressL1_le _ _
      _ ≤ ‖W t‖ * (‖gInv t‖ * ‖W t‖) := mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ ≤ E * (M * E) := mul_le_mul htE (mul_le_mul htM htE (norm_nonneg _) hM)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hE
      _ = _ := by ring
  have hSnonneg : 0 ≤ M * E ^ 2 := mul_nonneg hM (sq_nonneg E)
  obtain ⟨hS, hSbound⟩ := exists_memLp_fourThirds_of_ae_cap hSmeas hSnonneg hSp
  refine ⟨T, hST, ?_⟩
  intro z
  obtain ⟨hz, hZnorm⟩ := rootMovingFrequencyStressDivergence_time_bound hs hL G hG hGi hframe T hT p hp hpSlice hb
  have hFactor : 0 ≤ L * (3 * (2 * Real.pi)) :=
    mul_nonneg hL (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) Real.pi_pos.le))
  refine ⟨hS, hT, hz, ?_, ?_, hZnorm.trans (mul_le_mul_of_nonneg_left hTbound hFactor)⟩
  · simpa only [Lp.norm_toLp] using hSbound
  · simpa only [Lp.norm_toLp] using hTbound

end NavierStokes
