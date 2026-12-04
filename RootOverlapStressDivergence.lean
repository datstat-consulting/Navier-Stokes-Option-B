import RootBandlimitedLpSixTime
import RootBandlimitedLpThreeTime
import RootTerminalStressDivergence
import RootVelocityStressLp

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Stress" => Lp ComplexPressureStress 2 vol
local notation "LpThree" => Lp C³ 3 vol
local notation "LpSix" => Lp C³ 6 vol

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

private theorem ae_add_velocity_readout {p : ℝ≥0∞} {W Z : Packet} {w z : Lp C³ p vol}
    (hw : (W : V → C³) =ᵐ[vol] (w : V → C³)) (hz : (Z : V → C³) =ᵐ[vol] (z : V → C³)) :
    ((W + Z : Packet) : V → C³) =ᵐ[vol] ((w + z : Lp C³ p vol) : V → C³) := by
  filter_upwards [Lp.coeFn_add W Z, Lp.coeFn_add w z, hw, hz] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.add_apply, Pi.add_apply, h₃, h₄]

private theorem aestronglyMeasurable_raisedStressL2 {μ : Measure ℝ}
    (gInv : ℝ → C³ →L[ℂ] C³) (hg : AEStronglyMeasurable gInv μ)
    (w : ℝ → LpThree) (v : ℝ → LpSix)
    (hw : AEStronglyMeasurable w μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun t => rootVelocityStressL2 (w t) ((gInv t).compLpL 6 vol (v t))) μ := by
  have hg₆ := continuous_rootVelocitySixCoefficient.comp_aestronglyMeasurable hg
  have hraise := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hg₆.prodMk hv)
  exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((rootVelocityStressL2.continuous.comp_aestronglyMeasurable hw).prodMk hraise)

private theorem exists_rootOverlapStress_representatives {μ : Measure ℝ}
    (W U Z : ℝ → Packet) (hsigned : ∀ t, W t + Z t = U t)
    (W₃ Z₃ : ℝ → LpThree) (W₆ Z₆ : ℝ → LpSix)
    (hmW₃ : AEStronglyMeasurable W₃ μ) (hmZ₃ : AEStronglyMeasurable Z₃ μ)
    (hmW₆ : AEStronglyMeasurable W₆ μ) (hmZ₆ : AEStronglyMeasurable Z₆ μ)
    (hW₃ : ∀ᵐ t ∂μ, (W₃ t : V → C³) =ᵐ[vol] (W t : V → C³))
    (hZ₃ : ∀ᵐ t ∂μ, (Z₃ t : V → C³) =ᵐ[vol] (Z t : V → C³))
    (hW₆ : ∀ᵐ t ∂μ, (W₆ t : V → C³) =ᵐ[vol] (W t : V → C³))
    (hZ₆ : ∀ᵐ t ∂μ, (Z₆ t : V → C³) =ᵐ[vol] (Z t : V → C³))
    (gInv : ℝ → C³ →L[ℂ] C³) (hg : AEStronglyMeasurable gInv μ) :
    ∃ (Snew Sold : ℝ → Stress),
      (∀ᵐ t ∂μ, (velocityPressureStressL1 (U t) ((gInv t).compLpL 2 vol (U t)) : V → ComplexPressureStress)
        =ᵐ[vol] (Snew t : V → ComplexPressureStress)) ∧
      (∀ᵐ t ∂μ, (velocityPressureStressL1 (W t) ((gInv t).compLpL 2 vol (W t)) : V → ComplexPressureStress)
        =ᵐ[vol] (Sold t : V → ComplexPressureStress)) ∧
      AEStronglyMeasurable (fun t => Snew t - Sold t) μ ∧
      (∀ᵐ t ∂μ, (rootAffineStressIncrement (gInv t) (W t) (Z t) : V → ComplexPressureStress)
        =ᵐ[vol] ((Snew t - Sold t : Stress) : V → ComplexPressureStress)) := by
  let U₃ (t : ℝ) := W₃ t + Z₃ t
  let U₆ (t : ℝ) := W₆ t + Z₆ t
  have hUrep₃ : ∀ᵐ t ∂μ, (U t : V → C³) =ᵐ[vol] (U₃ t : V → C³) := by
    filter_upwards [hW₃, hZ₃] with t hw hz
    rw [← hsigned t]
    exact ae_add_velocity_readout hw.symm hz.symm
  have hUrep₆ : ∀ᵐ t ∂μ, (U t : V → C³) =ᵐ[vol] (U₆ t : V → C³) := by
    filter_upwards [hW₆, hZ₆] with t hw hz
    rw [← hsigned t]
    exact ae_add_velocity_readout hw.symm hz.symm
  let Snew (t : ℝ) := rootVelocityStressL2 (U₃ t) ((gInv t).compLpL 6 vol (U₆ t))
  let Sold (t : ℝ) := rootVelocityStressL2 (W₃ t) ((gInv t).compLpL 6 vol (W₆ t))
  have hSnew := aestronglyMeasurable_raisedStressL2 gInv hg U₃ U₆ (hmW₃.add hmZ₃) (hmW₆.add hmZ₆)
  have hSold := aestronglyMeasurable_raisedStressL2 gInv hg W₃ W₆ hmW₃ hmW₆
  have hnew : ∀ᵐ t ∂μ, (velocityPressureStressL1 (U t) ((gInv t).compLpL 2 vol (U t)) : V → ComplexPressureStress)
      =ᵐ[vol] (Snew t : V → ComplexPressureStress) := by
    filter_upwards [hUrep₃, hUrep₆] with t h₃ h₆
    exact ae_velocityPressureStressL1_eq_rootVelocityStressL2 (gInv t) (U t) (U₃ t) (U₆ t) h₃ h₆
  have hold : ∀ᵐ t ∂μ, (velocityPressureStressL1 (W t) ((gInv t).compLpL 2 vol (W t)) : V → ComplexPressureStress)
      =ᵐ[vol] (Sold t : V → ComplexPressureStress) := by
    filter_upwards [hW₃, hW₆] with t h₃ h₆
    exact ae_velocityPressureStressL1_eq_rootVelocityStressL2 (gInv t) (W t) (W₃ t) (W₆ t) h₃.symm h₆.symm
  refine ⟨Snew, Sold, hnew, hold, hSnew.sub hSold, ?_⟩
  filter_upwards [hnew, hold] with t hu hw
  rw [rootAffineStressIncrement, hsigned t]
  filter_upwards [hu, hw, Lp.coeFn_sub (Snew t) (Sold t),
    Lp.coeFn_sub (velocityPressureStressL1 (U t) ((gInv t).compLpL 2 vol (U t)))
      (velocityPressureStressL1 (W t) ((gInv t).compLpL 2 vol (W t)))] with x hu₀ hw₀ hs₀ h1
  rw [hs₀, h1, Pi.sub_apply, Pi.sub_apply, hu₀, hw₀]

set_option maxHeartbeats 3600000 in
/-- The two stresses compared when an isolated collar is replaced by
    its actual insertion have exact spatial representatives. Their
    projected divergence difference is small in the full four-thirds
    time norm if the predecessor overlap is small in the snapshot norm.
    The two radial dissipation budgets determine the time `L² L⁶` norms
    and do not depend on the upper radius of the common Fourier band. -/
theorem exists_rootOverlapStressDivergence_time_bound
    {μ : Measure ℝ} {F : Set V} (hF : IsCompact F)
    (W U : ℝ → Packet) (hW : AEStronglyMeasurable W μ) (hU : AEStronglyMeasurable U μ)
    (hWband : ∀ᵐ t ∂μ, W t ∈ packetFourierBand F)
    (hZband : ∀ᵐ t ∂μ, U t - W t ∈ packetFourierBand F)
    {A BW BZ : ℝ} (hA : 0 ≤ A) (hOverlap : ∀ᵐ t ∂μ, ‖U t - W t‖ ≤ A)
    (hWi : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2) μ)
    (hZi : Integrable (fun t => ∫ ξ, ‖radialFourierGradient (U t - W t) ξ‖ ^ 2) μ)
    (hWB : (∫ t, (∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2) ∂μ) ≤ BW)
    (hZB : (∫ t, (∫ ξ, ‖radialFourierGradient (U t - W t) ξ‖ ^ 2) ∂μ) ≤ BZ)
    (gInv : ℝ → C³ →L[ℂ] C³) (hg : AEStronglyMeasurable gInv μ)
    {M L s : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hs : 1 ≤ s)
    (hmetric : ∀ᵐ t ∂μ, ‖gInv t‖ ≤ M)
    (G : ℝ → C³ ≃L[ℂ] C³)
    (hG : Continuous (fun t => (G t).toContinuousLinearMap))
    (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    (hframe : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ L) :
    let C : ℝ := SNormLESNormFDerivOfEqConst C³ vol 2
    let Wcap := C * Real.sqrt (3 * BW)
    let Zcap := C * Real.sqrt (3 * BZ)
    ∃ (Snew Sold : ℝ → Stress),
      (∀ᵐ t ∂μ, (velocityPressureStressL1 (U t) ((gInv t).compLpL 2 vol (U t)) : V → ComplexPressureStress)
        =ᵐ[vol] (Snew t : V → ComplexPressureStress)) ∧
      (∀ᵐ t ∂μ, (velocityPressureStressL1 (W t) ((gInv t).compLpL 2 vol (W t)) : V → ComplexPressureStress)
        =ᵐ[vol] (Sold t : V → ComplexPressureStress)) ∧
      let R (t : ℝ) := affineBesselStressDivergence (G t) s hs (Snew t - Sold t)
      ∃ hR : MemLp R (4 / 3) μ,
        ‖hR.toLp R‖ ≤ (L * (3 * (2 * Real.pi))) * (M * (Real.sqrt (A * Zcap) * (2 * Wcap + Zcap))) := by
  intro C Wcap Zcap
  let Z (t : ℝ) := U t - W t
  have hZ := hU.sub hW
  have hsigned (t : ℝ) : W t + Z t = U t := by dsimp only [Z]; abel
  obtain ⟨W₆, hWrep₆, hW₆, hWcap⟩ :=
    exists_memLp_two_lpSix_of_ae_band_radialGradient_budget hF W hW hWband (B := BW) hWi hWB
  obtain ⟨Z₆, hZrep₆, hZ₆, hZcap⟩ :=
    exists_memLp_two_lpSix_of_ae_band_radialGradient_budget hF Z hZ hZband (B := BZ) hZi hZB
  obtain ⟨W₃, hW₃, hWrep₃⟩ := exists_aestronglyMeasurable_lpThree_of_ae_band hF W hW hWband
  obtain ⟨Z₃, hZ₃, hZrep₃⟩ := exists_aestronglyMeasurable_lpThree_of_ae_band hF Z hZ hZband
  obtain ⟨Snew, Sold, hnew, hold, hSm, hSrep⟩ := exists_rootOverlapStress_representatives
    W U Z hsigned W₃ Z₃ W₆ Z₆ hW₃ hZ₃ hW₆.aestronglyMeasurable hZ₆.aestronglyMeasurable
    hWrep₃ hZrep₃ hWrep₆ hZrep₆ gInv hg
  let S (t : ℝ) := Snew t - Sold t
  have htop : eLpNorm Z ∞ μ ≤ ENNReal.ofReal A := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound hOverlap
  have hZ₂ : MemLp Z ∞ μ := ⟨hZ, htop.trans_lt ENNReal.ofReal_lt_top⟩
  have hZ₂cap : ‖hZ₂.toLp Z‖ ≤ A := by
    rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal hA]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top htop
  have hZ₃₆ : ∀ᵐ t ∂μ, (Z₃ t : V → C³) =ᵐ[vol] (Z₆ t : V → C³) := by
    filter_upwards [hZrep₃, hZrep₆] with t h₃ h₆
    exact h₃.trans h₆.symm
  obtain ⟨hS, hScap⟩ := exists_memLp_rootAffineStressIncrement_L2_fourThirds
    gInv hM hmetric W Z W₆ Z₆ Z₃ hW₆ hZ₂ hZ₆ hZ₃ (hWrep₆.mono fun _ h => h.symm)
    (hZrep₃.mono fun _ h => h.symm) hZ₃₆ S hSm hSrep
  let P (v : ℝ × Stress) := affineBesselStressDivergence (G v.1) s hs v.2
  have hP : Continuous P := by
    apply continuous_iff_continuousAt.2
    intro v
    exact tendsto_affineBesselStressDivergence_of_frame_and_stress hs
      (D := fun x : ℝ × Stress => G x.1) (E := G v.1)
      (hG.comp continuous_fst).continuousAt (hGi.comp continuous_fst).continuousAt continuous_snd.continuousAt
  have hpath : AEStronglyMeasurable (fun t : ℝ => (t, S t)) μ :=
    continuous_id.aestronglyMeasurable.prodMk hS.aestronglyMeasurable
  have hcomp : AEStronglyMeasurable (P ∘ fun t : ℝ => (t, S t)) μ :=
    hP.comp_aestronglyMeasurable hpath
  have hR : AEStronglyMeasurable (fun t => affineBesselStressDivergence (G t) s hs (S t)) μ :=
    hcomp
  obtain ⟨h, hbound⟩ := exists_memLp_affineBesselStressDivergence_time_norm_le hs hL G S hS hframe hR
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul hZ₂cap hZcap (norm_nonneg _) hA)
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hWcap (by norm_num : (0 : ℝ) ≤ 2)) hZcap
  have hSbound := hScap.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hsqrt hsum (by positivity) (Real.sqrt_nonneg _)) hM)
  exact ⟨Snew, Sold, hnew, hold, h, hbound.trans (mul_le_mul_of_nonneg_left hSbound (by positivity))⟩

end NavierStokes
