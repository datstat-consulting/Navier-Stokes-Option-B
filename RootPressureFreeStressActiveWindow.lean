import RootCompactBandGradientTime
import RootPressureFreeStressSource

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "StressTwo" => Lp ComplexPressureStress 2 vol

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- A pointwise cap on a measurable time window gives the four-thirds
    time bound in terms of the window's measure. -/
theorem norm_toLp_fourThirds_le_of_supportedCap
    {Y : Type*} [NormedAddCommGroup Y] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {J : Set ℝ} (hJ : MeasurableSet J)
    {S : ℝ → Y} (hS : MemLp S (4 / 3) μ) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ᵐ t ∂μ, ‖S t‖ ≤ J.indicator (fun _ => C) t) :
    ‖hS.toLp S‖ ≤ C * (μ J).toReal ^ (3 / 4 : ℝ) := by
  let f (_ : ℝ) := C
  have hcomp : ∀ᵐ t ∂μ, ‖S t‖ ≤ ‖J.indicator f t‖ := by
    filter_upwards [hcap] with t ht
    exact ht.trans (le_abs_self _)
  have hb := eLpNorm_mono_ae (p := (4 / 3 : ℝ≥0∞)) hcomp
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hJ] at hb
  have hconst := eLpNorm_le_of_ae_bound (p := (4 / 3 : ℝ≥0∞)) (μ := μ.restrict J)
    (Eventually.of_forall fun t => (Real.norm_of_nonneg hC).le : ∀ᵐ t ∂(μ.restrict J), ‖f t‖ ≤ C)
  have hpow : ((4 / 3 : ℝ≥0∞).toReal)⁻¹ = (3 / 4 : ℝ) := by norm_num [ENNReal.toReal_div]
  rw [hpow, Measure.restrict_apply_univ] at hconst
  have hfinite := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (measure_ne_top μ J))
    (ENNReal.ofReal_ne_top (r := C))
  rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal hC, mul_comm] using
    ENNReal.toReal_mono hfinite (hb.trans hconst)

set_option maxHeartbeats 1050000 in
/-- The zero-extended velocity of a registered child window in one
    normalized compact band supplies the stress and selected divergence
    coordinates. The time bounds depend on the active window's length. -/
theorem exists_rootPressureFreeStress_source_coordinates_of_activeWindow
    {K : Set V} (hK : IsCompact K) :
    ∃ H ≥ (0 : ℝ), ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] {J : Set ℝ}
      (_ : MeasurableSet J)
      (w : ℝ → Packet) (_ : AEStronglyMeasurable w (μ.restrict J))
      (_ : ∀ t ∈ J, w t ∈ packetFourierBand K)
      {E : ℝ} (_ : 0 ≤ E) (_ : ∀ᵐ t ∂(μ.restrict J), ‖w t‖ ≤ E)
      (gInv : ℝ → C³ →L[ℂ] C³) (_ : AEStronglyMeasurable gInv μ)
      {M L : ℝ} (_ : 0 ≤ M) (_ : 0 ≤ L) (_ : ∀ᵐ t ∂μ, ‖gInv t‖ ≤ M)
      (G : ℝ → C³ ≃L[ℂ] C³)
      (_ : Continuous (fun t => (G t).toContinuousLinearMap))
      (_ : Continuous (fun t => (G t).symm.toContinuousLinearMap))
      (_ : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ L)
      {s : ℝ} (hs : 1 ≤ s) (p : ℝ → V → ℝ) (hp : Measurable (Function.uncurry p))
      (hb : ∀ t ξ, |p t ξ| ≤ 1),
      let hpSlice (t : ℝ) : Measurable (p t) := hp.comp (measurable_const.prodMk measurable_id)
      let W := J.indicator w
      let S (t : ℝ) := velocityPressureStressL1 (W t) ((gInv t).compLpL 2 vol (W t))
      let B := H ^ 2 * E ^ 2 * (μ J).toReal
      let U := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) * Real.sqrt (3 * B)
      let StressCap := M * (Real.sqrt (E * U) * U)
      ∃ T : ℝ → StressTwo,
        (∀ t, (S t : V → ComplexPressureStress) =ᵐ[vol] (T t : V → ComplexPressureStress)) ∧
        (∀ t ∉ J, T t = 0) ∧
        let z (t : ℝ) := rootVectorFrequencyMultiplier (p t) (hpSlice t) (hb t)
          (affineBesselStressDivergence (G t) s hs (T t))
        MemLp S (4 / 3) μ ∧ MemLp T (4 / 3) μ ∧ MemLp z (4 / 3) μ ∧
          (eLpNorm S (4 / 3) μ).toReal ≤ M * E ^ 2 * (μ J).toReal ^ (3 / 4 : ℝ) ∧
          (eLpNorm T (4 / 3) μ).toReal ≤ StressCap ∧
          (eLpNorm z (4 / 3) μ).toReal ≤ (L * (3 * (2 * Real.pi))) * StressCap := by
  obtain ⟨H, hH, hGrad⟩ := exists_compactBand_radialFourierGradient_time_budget hK
  refine ⟨H, hH, ?_⟩
  intro μ _ J hJ w hw hwBand E hE hwEnergy gInv hInv M L hM hL hmetric G hG hGi hframe s hs p hp hb
    hpSlice W S B U StressCap
  have hW : AEStronglyMeasurable W μ := (aestronglyMeasurable_indicator_iff hJ).2 hw
  have hzOutside (t : ℝ) (ht : t ∉ J) : W t = 0 := indicator_of_notMem ht w
  have hzero : ∀ᵐ t ∂μ, t ∉ J → W t = 0 := Eventually.of_forall hzOutside
  have hband (t : ℝ) : W t ∈ packetFourierBand K := by
    by_cases ht : t ∈ J
    · rw [show W t = w t from indicator_of_mem ht w]
      exact hwBand t ht
    · rw [hzOutside t ht]
      exact (packetFourierBand K).zero_mem
  have hEnergy : ∀ᵐ t ∂μ, ‖W t‖ ≤ E := by
    filter_upwards [(ae_restrict_iff' hJ).mp hwEnergy] with t htE
    by_cases ht : t ∈ J
    · rw [show W t = w t from indicator_of_mem ht w]
      exact htE ht
    · rw [hzOutside t ht, norm_zero]
      exact hE
  obtain ⟨hGradInt, hGradBound⟩ := hGrad hJ W hW hband hzero hE hEnergy
  obtain ⟨T, hST, hS, hT, hz, _, hTbound, hZbound⟩ :=
    exists_rootPressureFreeStress_source_coordinates W hW hK hband hE hEnergy hGradInt hGradBound
      gInv hInv hM hL hmetric G hG hGi hframe hs p hp hb
  have hTzero (t : ℝ) (ht : t ∉ J) : T t = 0 := by
    have hSzero : S t = 0 := by
      apply norm_le_zero_iff.mp
      refine (norm_velocityPressureStressL1_le (W t) _).trans_eq ?_
      rw [hzOutside t ht, norm_zero, zero_mul]
    have hrepr : (T t : V → ComplexPressureStress) =ᵐ[vol] (S t : V → ComplexPressureStress) :=
      (hST t).symm
    rw [hSzero] at hrepr
    apply Lp.ext
    exact (hrepr.trans (Lp.coeFn_zero (E := ComplexPressureStress) (μ := vol) (p := 1))).trans
      (Lp.coeFn_zero (E := ComplexPressureStress) (μ := vol) (p := 2)).symm
  have hpoint : ∀ᵐ t ∂μ, ‖S t‖ ≤ J.indicator (fun _ => M * E ^ 2) t := by
    filter_upwards [hEnergy, hmetric, hzero] with t htE htM htZero
    have hNorm := norm_velocityPressureStressL1_le (W t) ((gInv t).compLpL 2 vol (W t))
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht]
      have hRaised := ((gInv t).compLpL 2 vol).le_of_opNorm_le (gInv t).norm_compLpL_le (W t)
      calc
        _ ≤ ‖W t‖ * ‖(gInv t).compLpL 2 vol (W t)‖ := hNorm
        _ ≤ ‖W t‖ * (‖gInv t‖ * ‖W t‖) := mul_le_mul_of_nonneg_left hRaised (norm_nonneg _)
        _ ≤ E * (M * E) := mul_le_mul htE (mul_le_mul htM htE (norm_nonneg _) hM)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hE
        _ = _ := by ring
    · rw [indicator_of_notMem ht]
      refine hNorm.trans_eq ?_
      rw [htZero ht, norm_zero, zero_mul]
  refine ⟨T, hST, hTzero, hS, hT, hz, ?_, hTbound, hZbound⟩
  simpa only [Lp.norm_toLp] using
    norm_toLp_fourThirds_le_of_supportedCap hJ hS (mul_nonneg hM (sq_nonneg E)) hpoint

end NavierStokes
