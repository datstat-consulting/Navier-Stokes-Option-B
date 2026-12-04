import AffineCoreQuadraticResidual
import RootMaskedCollarForce
import RootPressureFreeStressActiveWindow
import RootProjectedStressForce

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

theorem aestronglyMeasurable_affineBesselConvectionL1
    {μ : Measure ℝ} (G : ℝ → C³ ≃L[ℂ] C³)
    (hG : Continuous (fun t => (G t).toContinuousLinearMap))
    (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    (gInv : ℝ → C³ →L[ℂ] C³) (hInv : AEStronglyMeasurable gInv μ)
    (u v : ℝ → Packet) (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun t => affineBesselConvectionL1 (G t) (gInv t) (u t) (v t)) μ := by
  let X := ℝ × (C³ →L[ℂ] C³) × Packet × Packet
  let F (x : X) := affineBesselConvectionL1 (G x.1) x.2.1 x.2.2.1 x.2.2.2
  have hF : Continuous F := continuous_affineBesselConvectionL1
    (hG.comp continuous_fst) (hGi.comp continuous_fst) (continuous_fst.comp continuous_snd)
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
    (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hId : AEStronglyMeasurable (fun t : ℝ => t) μ := continuous_id.aestronglyMeasurable
  have hPath : AEStronglyMeasurable (fun t : ℝ => ((t, gInv t, u t, v t) : X)) μ :=
    hId.prodMk (hInv.prodMk (hu.prodMk hv))
  have hComp : AEStronglyMeasurable (F ∘ fun t : ℝ => ((t, gInv t, u t, v t) : X)) μ :=
    hF.comp_aestronglyMeasurable hPath
  exact hComp

private theorem continuous_rootConvectionCollarMultiplier
    {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) :
    Continuous (rootVectorFrequencyMultiplier p hp hb) := by
  let F := Lp.fourierTransformₗᵢ V C³
  have hProjected := continuous_rootFrequencyProjectedForce hp hb
  have hComp : Continuous (F ∘ rootFrequencyProjectedForce p hp hb ∘ F.symm) :=
    F.continuous.comp (hProjected.comp F.symm.continuous)
  have hEq : F ∘ rootFrequencyProjectedForce p hp hb ∘ F.symm = rootVectorFrequencyMultiplier p hp hb := by
    funext v
    change F (F.symm (rootVectorFrequencyMultiplier p hp hb (F (F.symm v)))) =
      rootVectorFrequencyMultiplier p hp hb v
    simp only [LinearIsometryEquiv.apply_symm_apply]
  rwa [hEq] at hComp

set_option maxHeartbeats 1600000 in
/-- A fixed input collar realizes the exact bilinear convection of two
    active-window velocities as an L² force. The finite phase mask and
    outer Fourier projection give one of the positive mixed residual
    terms on the child chart. -/
theorem exists_rootActiveWindowMaskedConvection {Kin : Set V} (hKin : IsCompact Kin) :
    ∃ B : Packet →L[ℝ] Packet,
      ∀ {ι : Type} {μ : Measure ℝ} [IsFiniteMeasure μ]
      {Kout : Set V} {pOuter : V → ℝ} (hpOuter : Measurable pOuter) (hbOuter : ∀ ξ, |pOuter ξ| ≤ 1)
      (_ : ∀ ξ ∉ Kout, pOuter ξ = 0)
      (I : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
      (_ : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
      (_ : ∀ j ∈ I, ∀ ξ ∉ Kin, p j ξ = 0)
      (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
      (m : ℝ → ι → V × V → ℝ) (_ : ∀ j ∈ I, Measurable (fun z : ℝ × (V × V) => m z.1 j z.2))
      (hm : ∀ t j, Measurable (m t j)) (hm₁ : ∀ t j z, |m t j z| ≤ 1)
      (_ : ∀ t j z, 0 ≤ m t j z)
      {J : Set ℝ} (_ : MeasurableSet J)
      (u v : ℝ → Packet) (_ : AEStronglyMeasurable u (μ.restrict J)) (_ : AEStronglyMeasurable v (μ.restrict J))
      {Eu Ev : ℝ} (_ : 0 ≤ Eu) (_ : 0 ≤ Ev)
      (_ : ∀ᵐ t ∂μ.restrict J, ‖u t‖ ≤ Eu) (_ : ∀ᵐ t ∂μ.restrict J, ‖v t‖ ≤ Ev)
      (gInv : ℝ → C³ →L[ℂ] C³) (_ : AEStronglyMeasurable gInv μ)
      {M L : ℝ} (_ : 0 ≤ M) (_ : 0 ≤ L) (_ : ∀ᵐ t ∂μ, ‖gInv t‖ ≤ M)
      (G : ℝ → C³ ≃L[ℂ] C³)
      (_ : Continuous (fun t => (G t).toContinuousLinearMap))
      (_ : Continuous (fun t => (G t).symm.toContinuousLinearMap))
      (_ : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ L),
      let U := J.indicator u
      let V' := J.indicator v
      let conv (t : ℝ) := affineBesselConvectionL1 (G t) (gInv t) (U t) (V' t)
      let c := Kin.indicator (fun _ => (1 : ℝ))
      let hc : Measurable c := measurable_const.indicator hKin.isClosed.measurableSet
      let hbC : ∀ ξ, |c ξ| ≤ 1 := fun ξ => by
        classical
        by_cases hξ : ξ ∈ Kin <;> simp [c, hξ]
      let z (t : ℝ) := rootVectorFrequencyMultiplier c hc hbC (conv t)
      let raw (t : ℝ) := B (z t)
      let Q (t : ℝ) := finiteRootVelocity I p hp hb ψ hψ (m t) (hm t) (hm₁ t)
      let child (t : ℝ) := rootFrequencyProjectedForce pOuter hpOuter hbOuter (Q t (raw t))
      let cap := ‖B‖ * ((L * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm))) * M) * (Eu * Ev)
      (∀ t, raw t ∈ packetFourierBand Kin ∧ negativeBesselSnapshot 3 (by norm_num) (raw t) = z t) ∧
      (∀ t x, (∀ᵐ ξ ∂vol, ξ ∈ Kin → negativeBesselSnapshot 3 (by norm_num) x ξ = conv t ξ) →
        rootFrequencyProjectedForce pOuter hpOuter hbOuter (Q t x) = child t) ∧
      (∀ t, child t ∈ packetFourierBand Kout) ∧
      MemLp child (4 / 3) μ ∧
      (eLpNorm child (4 / 3) μ).toReal ≤ cap * (μ J).toReal ^ (3 / 4 : ℝ) := by
  classical
  obtain ⟨B, hB⟩ := exists_root_bandedForce_realization hKin 3 (by norm_num)
  refine ⟨B, ?_⟩
  intro ι μ _ Kout pOuter hpOuter hbOuter hOuter I p hp hb hPart hCollar ψ hψ m hJoint hm hm₁ hm₀
    J hJ u v hu hv Eu Ev hEu hEv huCap hvCap gInv hInv M L hM hL hMetric G hG hGi hFrame
    U V' conv c hc hbC z raw Q child cap
  have hUs : AEStronglyMeasurable U μ := (aestronglyMeasurable_indicator_iff hJ).2 hu
  have hVs : AEStronglyMeasurable V' μ := (aestronglyMeasurable_indicator_iff hJ).2 hv
  have hCs : AEStronglyMeasurable conv μ := aestronglyMeasurable_affineBesselConvectionL1 G hG hGi gInv hInv U V' hUs hVs
  have hRaw (t : ℝ) : raw t ∈ packetFourierBand Kin ∧ negativeBesselSnapshot 3 (by norm_num) (raw t) = z t := by
    refine hB (z t) ?_
    filter_upwards [coeFn_rootVectorFrequencyMultiplier hc hbC (conv t)] with ξ hξ hOutside
    change z t ξ = 0
    rw [hξ, show c ξ = 0 from indicator_of_notMem hOutside _, Complex.ofReal_zero, zero_smul]
  have hExact (t : ℝ) (x : Packet) (hX : ∀ᵐ ξ ∂vol, ξ ∈ Kin →
      negativeBesselSnapshot 3 (by norm_num) x ξ = conv t ξ) :
      rootFrequencyProjectedForce pOuter hpOuter hbOuter (Q t x) = child t := by
    have hFourier : ∀ᵐ ξ ∂vol, ξ ∈ Kin → (𝓕 x : Packet) ξ = (𝓕 (raw t) : Packet) ξ := by
      have hR := represents_negativeBesselSnapshot 3 (by norm_num) (raw t)
      rw [(hRaw t).2] at hR
      filter_upwards [hX, represents_negativeBesselSnapshot 3 (by norm_num) x, hR,
        coeFn_rootVectorFrequencyMultiplier hc hbC (conv t)] with ξ hX hXRep hRRep hOn hInside
      have hZ : z t ξ = conv t ξ := by
        rw [show z t ξ = _ from hOn, show c ξ = 1 from indicator_of_mem hInside _,
          Complex.ofReal_one, one_smul]
      exact (smul_right_injective C³ (annularSobolevWeight_pos (-3) ξ).ne')
        (hXRep.symm.trans ((hX hInside).trans (hZ.symm.trans hRRep)))
    exact congrArg (rootFrequencyProjectedForce pOuter hpOuter hbOuter)
      (finiteRootVelocity_eq_of_fourier_eq_on I p hp hb ψ hψ (m t) (hm t) (hm₁ t) hCollar hFourier)
  have hZs : AEStronglyMeasurable z μ :=
    (continuous_rootConvectionCollarMultiplier hc hbC).comp_aestronglyMeasurable hCs
  have hRaws : AEStronglyMeasurable raw μ := B.continuous.comp_aestronglyMeasurable hZs
  have hQs : AEStronglyMeasurable (fun t => Q t (raw t)) μ :=
    aestronglyMeasurable_finiteRootVelocity_of_joint_mask I p hp hb ψ hψ m hJoint hm hm₁ hRaws
  have hFs : AEStronglyMeasurable child μ :=
    (continuous_rootFrequencyProjectedForce hpOuter hbOuter).comp_aestronglyMeasurable hQs
  have hFactor : 0 ≤ (3 : ℝ) * ((2 * Real.pi) * inverseBesselWeightTwoNorm) := by
    unfold inverseBesselWeightTwoNorm
    positivity
  have hCap : 0 ≤ cap := by
    dsimp only [cap]
    exact mul_nonneg (mul_nonneg (norm_nonneg B) (mul_nonneg (mul_nonneg hL hFactor) hM))
      (mul_nonneg hEu hEv)
  have hFpoint : ∀ᵐ t ∂μ, ‖child t‖ ≤ J.indicator (fun _ => cap) t := by
    filter_upwards [hMetric, hFrame, (ae_restrict_iff' hJ).mp huCap, (ae_restrict_iff' hJ).mp hvCap]
      with t hMetric hFrame huCap hvCap
    have hBilin := norm_affineBesselConvectionL1_le (G t) (gInv t) (U t) (V' t)
    have hzBound : ‖z t‖ ≤ ‖conv t‖ :=
      Lp.norm_le_norm_of_ae_le (ae_norm_rootVectorFrequencyMultiplier_le hc hbC (conv t))
    have hFbound : ‖child t‖ ≤ ‖B‖ * ‖conv t‖ := by
      calc
        _ ≤ ‖Q t (raw t)‖ := norm_rootFrequencyProjectedForce_le hpOuter hbOuter _
        _ ≤ ‖raw t‖ := norm_finiteRootVelocity_le I p hp hb hPart ψ hψ (m t) (hm t) (hm₁ t) (hm₀ t) (raw t)
        _ ≤ ‖B‖ * ‖z t‖ := B.le_opNorm (z t)
        _ ≤ _ := mul_le_mul_of_nonneg_left hzBound (norm_nonneg _)
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht]
      have hc₁ : affineBesselConvectionL1Bound (G t) (gInv t) ≤
          (L * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm))) * M := by
        unfold affineBesselConvectionL1Bound
        exact mul_le_mul (mul_le_mul_of_nonneg_right hFrame hFactor) hMetric (norm_nonneg _)
          (mul_nonneg hL hFactor)
      have hu' : ‖U t‖ ≤ Eu := by rw [show U t = u t from indicator_of_mem ht _]; exact huCap ht
      have hv' : ‖V' t‖ ≤ Ev := by rw [show V' t = v t from indicator_of_mem ht _]; exact hvCap ht
      calc
        _ ≤ ‖B‖ * (affineBesselConvectionL1Bound (G t) (gInv t) * (‖U t‖ * ‖V' t‖)) :=
          hFbound.trans (mul_le_mul_of_nonneg_left hBilin (norm_nonneg _))
        _ ≤ ‖B‖ * (((L * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm))) * M) * (Eu * Ev)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc₁ (mul_le_mul hu' hv' (norm_nonneg _) hEu)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (mul_nonneg hL hFactor) hM)) (norm_nonneg _)
        _ = cap := (mul_assoc _ _ _).symm
    · rw [indicator_of_notMem ht]
      have hZero : ‖conv t‖ ≤ 0 := by
        refine hBilin.trans_eq ?_
        rw [show U t = 0 from indicator_of_notMem ht _, norm_zero, zero_mul, mul_zero]
      exact hFbound.trans ((mul_le_mul_of_nonneg_left hZero (norm_nonneg B)).trans_eq (mul_zero _))
  have hF : MemLp child (4 / 3) μ := MemLp.of_bound hFs cap (hFpoint.mono fun t ht => by
    by_cases h : t ∈ J
    · simpa only [indicator_of_mem h] using ht
    · exact (ht.trans_eq (indicator_of_notMem h _)).trans hCap)
  have hNorm := norm_toLp_fourThirds_le_of_supportedCap hJ hF hCap hFpoint
  exact ⟨hRaw, hExact, fun t => rootFrequencyProjectedForce_mem_packetFourierBand hpOuter hbOuter hOuter _,
    hF, by simpa only [Lp.norm_toLp] using hNorm⟩

end NavierStokes
