import RootActiveWindowMixedConvection
import AffineAnnularBundleParents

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

set_option maxHeartbeats 1700000 in
/-- The exact projected residuals E¹¹, E¹² and E¹³ of a child use the
    decomposition `Y = P W` and `C = W − Y`. A single inverse weight
    on the output annulus gives their physical force representatives. -/
theorem exists_rootActiveWindowAnnularCollarConvection {K : Set V} (hK : IsCompact K)
    (p : 𝓢(V, ℂ)) (hp : ∀ ξ, ‖p ξ‖ ≤ 1) (hsupp : ∀ ξ ∉ K, p ξ = 0) :
    ∃ B : Packet →L[ℝ] Packet,
      ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] {J : Set ℝ} (_ : MeasurableSet J)
        (w : ℝ → Packet) (_ : AEStronglyMeasurable w (μ.restrict J))
        {E : ℝ} (_ : 0 ≤ E) (_ : ∀ᵐ t ∂μ.restrict J, ‖w t‖ ≤ E)
        (gInv : ℝ → C³ →L[ℂ] C³) (_ : AEStronglyMeasurable gInv μ)
        {M L : ℝ} (_ : 0 ≤ M) (_ : 0 ≤ L) (_ : ∀ᵐ t ∂μ, ‖gInv t‖ ≤ M)
        (G : ℝ → C³ ≃L[ℂ] C³)
        (_ : Continuous fun t => (G t).toContinuousLinearMap)
        (_ : Continuous fun t => (G t).symm.toContinuousLinearMap)
        (_ : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ L),
        let Y (t : ℝ) := affineAnnularVelocity p (w t)
        let C (t : ℝ) := w t - Y t
        let pair (i : Fin 3) := rootMixedConvectionInputs (J.indicator Y) (J.indicator C) i
        let cap (i : Fin 3) := rootMixedConvectionInputs E (2 * E) i
        let coord (i : Fin 3) (t : ℝ) := schwartzCutoffL2 p
          (affineBesselConvectionL1 (G t) (gInv t) ((pair i).1 t) ((pair i).2 t))
        let child (i : Fin 3) (t : ℝ) := B (coord i t)
        ∀ i : Fin 3,
          (∀ t, child i t ∈ packetFourierBand K ∧ negativeBesselSnapshot 3 (by norm_num) (child i t) = coord i t) ∧
          MemLp (child i) (4 / 3) μ ∧
          (eLpNorm (child i) (4 / 3) μ).toReal ≤
            (‖B‖ * ((L * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm))) * M) *
              ((cap i).1 * (cap i).2)) * (μ J).toReal ^ (3 / 4 : ℝ) := by
  classical
  obtain ⟨B, hB⟩ := exists_root_bandedForce_realization hK 3 (by norm_num)
  refine ⟨B, ?_⟩
  intro μ _ J hJ w hw E hE hEnergy gInv hInv M L hM hL hMetric G hG hGi hFrame Y C pair cap coord child i
  have hY : AEStronglyMeasurable Y (μ.restrict J) :=
    (continuous_affineAnnularVelocity p).comp_aestronglyMeasurable hw
  have hC : AEStronglyMeasurable C (μ.restrict J) := hw.sub hY
  have hYcap : ∀ᵐ t ∂μ.restrict J, ‖Y t‖ ≤ E := by
    filter_upwards [hEnergy] with t ht
    exact ((affineAnnularVelocityRealCLM p).le_of_opNorm_le
      (norm_affineAnnularVelocityRealCLM_le_one p hp) (w t)).trans (by simpa using ht)
  have hCcap : ∀ᵐ t ∂μ.restrict J, ‖C t‖ ≤ 2 * E := by
    filter_upwards [hEnergy, hYcap] with t h₁ h₂
    exact ((norm_sub_le _ _).trans (add_le_add h₁ h₂)).trans_eq (two_mul E).symm
  have hY' : AEStronglyMeasurable (J.indicator Y) μ := (aestronglyMeasurable_indicator_iff hJ).2 hY
  have hC' : AEStronglyMeasurable (J.indicator C) μ := (aestronglyMeasurable_indicator_iff hJ).2 hC
  have hPairMeas : AEStronglyMeasurable (pair i).1 μ ∧ AEStronglyMeasurable (pair i).2 μ := by
    fin_cases i
    · exact ⟨hY', hC'⟩
    · exact ⟨hC', hY'⟩
    · exact ⟨hC', hC'⟩
  have hPairNonneg : 0 ≤ (cap i).1 ∧ 0 ≤ (cap i).2 := by
    have h₂ : 0 ≤ 2 * E := mul_nonneg (by norm_num) hE
    fin_cases i
    · exact ⟨hE, h₂⟩
    · exact ⟨h₂, hE⟩
    · exact ⟨h₂, h₂⟩
  have hPairBound : ∀ᵐ t ∂μ, t ∈ J → ‖(pair i).1 t‖ ≤ (cap i).1 ∧ ‖(pair i).2 t‖ ≤ (cap i).2 := by
    filter_upwards [(ae_restrict_iff' hJ).mp hYcap, (ae_restrict_iff' hJ).mp hCcap] with t h₁ h₂ ht
    have hYt : ‖J.indicator Y t‖ ≤ E := by rw [indicator_of_mem ht]; exact h₁ ht
    have hCt : ‖J.indicator C t‖ ≤ 2 * E := by rw [indicator_of_mem ht]; exact h₂ ht
    fin_cases i
    · exact ⟨hYt, hCt⟩
    · exact ⟨hCt, hYt⟩
    · exact ⟨hCt, hCt⟩
  have hPairZero (t : ℝ) (ht : t ∉ J) : (pair i).1 t = 0 := by
    fin_cases i
    · exact indicator_of_notMem ht Y
    · exact indicator_of_notMem ht C
    · exact indicator_of_notMem ht C
  let conv (t : ℝ) := affineBesselConvectionL1 (G t) (gInv t) ((pair i).1 t) ((pair i).2 t)
  have hConv := aestronglyMeasurable_affineBesselConvectionL1 G hG hGi gInv hInv
    (pair i).1 (pair i).2 hPairMeas.1 hPairMeas.2
  have hChild : AEStronglyMeasurable (child i) μ := B.continuous.comp_aestronglyMeasurable
    ((schwartzCutoffL2CLM p).continuous.comp_aestronglyMeasurable hConv)
  have hRaw (t : ℝ) : child i t ∈ packetFourierBand K ∧
      negativeBesselSnapshot 3 (by norm_num) (child i t) = coord i t := by
    apply hB (coord i t)
    filter_upwards [coeFn_schwartzCutoffL2 p (conv t)] with ξ hξ hOutside
    rw [show coord i t ξ = p ξ • conv t ξ from hξ, hsupp ξ hOutside, zero_smul]
  let F := (3 : ℝ) * ((2 * Real.pi) * inverseBesselWeightTwoNorm)
  let b := ‖B‖ * ((L * F) * M) * ((cap i).1 * (cap i).2)
  have hF : 0 ≤ F := by unfold F inverseBesselWeightTwoNorm; positivity
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hL hF) hM))
    (mul_nonneg hPairNonneg.1 hPairNonneg.2)
  have hPoint : ∀ᵐ t ∂μ, ‖child i t‖ ≤ J.indicator (fun _ => b) t := by
    filter_upwards [hPairBound, hMetric, hFrame] with t hPair hMt hLt
    have hCut : ‖coord i t‖ ≤ ‖conv t‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [coeFn_schwartzCutoffL2 p (conv t)] with ξ hξ
      change ‖schwartzCutoffL2 p (conv t) ξ‖ ≤ ‖conv t ξ‖
      rw [hξ, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hp ξ)
    have hBound := (B.le_opNorm (coord i t)).trans (mul_le_mul_of_nonneg_left hCut (norm_nonneg _))
    have hConvBound := norm_affineBesselConvectionL1_le (G t) (gInv t) ((pair i).1 t) ((pair i).2 t)
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht]
      have hConst : affineBesselConvectionL1Bound (G t) (gInv t) ≤ (L * F) * M := by
        unfold affineBesselConvectionL1Bound
        exact mul_le_mul (mul_le_mul_of_nonneg_right hLt hF) hMt (norm_nonneg _)
          (mul_nonneg hL hF)
      have hProduct := mul_le_mul (hPair ht).1 (hPair ht).2 (norm_nonneg _) hPairNonneg.1
      calc
        _ ≤ ‖B‖ * (affineBesselConvectionL1Bound (G t) (gInv t) *
            (‖(pair i).1 t‖ * ‖(pair i).2 t‖)) :=
          hBound.trans (mul_le_mul_of_nonneg_left hConvBound (norm_nonneg _))
        _ ≤ ‖B‖ * (((L * F) * M) * ((cap i).1 * (cap i).2)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul hConst hProduct
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (mul_nonneg hL hF) hM)) (norm_nonneg _)
        _ = b := (mul_assoc _ _ _).symm
    · rw [indicator_of_notMem ht]
      have hZero : ‖conv t‖ ≤ 0 := by
        refine hConvBound.trans_eq ?_
        rw [hPairZero t ht, norm_zero, zero_mul, mul_zero]
      exact hBound.trans ((mul_le_mul_of_nonneg_left hZero (norm_nonneg _)).trans_eq (mul_zero _))
  have hMem : MemLp (child i) (4 / 3) μ := MemLp.of_bound hChild b (hPoint.mono fun t ht => by
    by_cases h : t ∈ J
    · simpa only [indicator_of_mem h] using ht
    · exact (ht.trans_eq (indicator_of_notMem h _)).trans hb)
  exact ⟨hRaw, hMem, by simpa only [Lp.norm_toLp, b, F] using
    norm_toLp_fourThirds_le_of_supportedCap hJ hMem hb hPoint⟩

end NavierStokes
