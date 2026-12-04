import RootOverlapInputPhaseFourThirds
import RootForcePacketMeasurability
import RootParabolicClockMeasurability
import AffineResidualBridge

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 2550000 in
private theorem memLp_rootParabolicForcePacket_le
    {q L E : ℝ} (hq : 1 ≤ q) (hL : 0 ≤ L) (origin a b : ℝ)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hAc : Continuous (fun t => (A t).toContinuousLinearMap))
    (offset : ℝ → V) (hoffset : Continuous offset) (D : ℝ → C³ →L[ℂ] C³) (hDc : Continuous D)
    (child : ℝ → Packet) :
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν := (volume : Measure ℝ).restrict (Icc (σ a) (σ b))
    let R (t : ℝ) := rootParabolicForcePacket q (zero_lt_one.trans_le hq)
      (A t) (hdet t) (offset t) (D t) (child (σ t))
    (∀ᵐ t ∂μ, ‖D t‖ ≤ L) → MemLp child (4 / 3) ν → (eLpNorm child (4 / 3) ν).toReal ≤ E →
    MemLp R (4 / 3) μ ∧ (eLpNorm R (4 / 3) μ).toReal ≤ L * E := by
  intro σ μ ν R hD hChild hChildCap
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hInput : AEStronglyMeasurable (fun t => child (σ t)) μ :=
    aestronglyMeasurable_parabolicTime_on_Icc (child := child) hq₀ origin a b hChild.aestronglyMeasurable
  let pull (p : ℝ × Packet) : Packet := rootParabolicForcePacket q (zero_lt_one.trans_le hq)
    (A p.1) (hdet p.1) (offset p.1) (D p.1) p.2
  let path (t : ℝ) : ℝ × Packet := (t, child (σ t))
  have hPull : Continuous pull := continuous_rootParabolicForcePacket_uncurry hq₀ A hdet hAc offset hoffset D hDc
  have hTime : AEStronglyMeasurable (id : ℝ → ℝ) μ := continuous_id.aestronglyMeasurable
  have hPair : AEStronglyMeasurable path μ := hTime.prodMk hInput
  have hComposed : AEStronglyMeasurable (pull ∘ path) μ := hPull.comp_aestronglyMeasurable hPair
  have hR : AEStronglyMeasurable R μ := by
    simpa only [R, pull, path, Function.comp_apply] using hComposed
  have hPoint : ∀ᵐ t ∂μ, ‖R t‖ ≤ q ^ (3 / 2 : ℝ) * L * ‖child (σ t)‖ := by
    filter_upwards [hD] with t ht
    have hs : 0 ≤ q ^ (3 / 2 : ℝ) := Real.rpow_nonneg hq₀.le _
    calc
      _ ≤ q ^ (3 / 2 : ℝ) * ‖D t‖ * ‖child (σ t)‖ :=
        norm_rootParabolicForcePacket_le_of_one_le hq (A t) (hdet t) (offset t) (D t) (child (σ t))
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hs) (norm_nonneg _)
  have hPow : Integrable (fun t => ‖child t‖ ^ (4 / 3 : ℝ)) ν := by
    simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using
      hChild.integrable_norm_rpow (by norm_num : (4 / 3 : ℝ≥0∞) ≠ 0)
        (by finiteness : (4 / 3 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨_, hRLp, hRBound⟩ := exists_memLp_parabolic_timeNorm_bound_on_Icc (H := Packet) (K := Packet)
    hq₀ hL origin a b child R
    hChild.aestronglyMeasurable hR hPow hPoint
  have hLpBound : (eLpNorm R (4 / 3) μ).toReal ≤ L * (eLpNorm child (4 / 3) ν).toReal := by
    simpa only [Lp.norm_toLp] using hRBound
  exact ⟨hRLp, hLpBound.trans (mul_le_mul_of_nonneg_left hChildCap hL)⟩

set_option maxHeartbeats 2300000 in
/-- A child's force contributes to localized energy work on its active
    window. The parabolic time change preserves its four-thirds bound,
    and the root window supplies the factor `q^(-1/2)` in the work. -/
theorem abs_integral_rootParabolicForce_energyWork_le
    {q T L E M : ℝ} (hq : 1 ≤ q) (hT : 0 ≤ T) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (origin a b : ℝ) (hab : a ≤ b) (hWindow : q ^ 2 * (b - a) ≤ T)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hAc : Continuous (fun t => (A t).toContinuousLinearMap))
    (offset : ℝ → V) (hoffset : Continuous offset) (D : ℝ → C³ →L[ℂ] C³) (hDc : Continuous D)
    (child test : ℝ → Packet) :
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν := (volume : Measure ℝ).restrict (Icc (σ a) (σ b))
    let R (t : ℝ) := rootParabolicForcePacket q (zero_lt_one.trans_le hq)
      (A t) (hdet t) (offset t) (D t) (child (σ t))
    (∀ᵐ t ∂μ, ‖D t‖ ≤ L) →
    MemLp child (4 / 3) ν → (eLpNorm child (4 / 3) ν).toReal ≤ E →
    AEStronglyMeasurable test μ → (∀ᵐ t ∂μ, ‖test t‖ ≤ M) →
    MemLp R (4 / 3) μ ∧ (eLpNorm R (4 / 3) μ).toReal ≤ L * E ∧
      Integrable (fun t => (⟪R t, test t⟫_ℂ).re) μ ∧
      |∫ t, (⟪R t, test t⟫_ℂ).re ∂μ| ≤ ((L * E) * M * T ^ (1 / 4 : ℝ)) * q ^ (-(1 / 2) : ℝ) := by
  intro σ μ ν R hD hChild hChildCap hTest hTestCap
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  obtain ⟨hRLp, hRCap⟩ : MemLp R (4 / 3) μ ∧ (eLpNorm R (4 / 3) μ).toReal ≤ L * E :=
    memLp_rootParabolicForcePacket_le hq hL origin a b A hdet hAc offset hoffset D hDc child hD hChild hChildCap
  have hTestLp : MemLp test 4 μ := MemLp.of_bound hTest M hTestCap
  have hMeasure : (μ univ).toReal = b - a := by
    rw [show μ univ = (volume : Measure ℝ) (Icc a b) from Measure.restrict_apply_univ _,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hTestNorm : (eLpNorm test 4 μ).toReal ≤ M * (b - a) ^ (1 / 4 : ℝ) := by
    have h := eLpNorm_le_of_ae_bound (p := (4 : ℝ≥0∞)) hTestCap
    rw [show ((4 : ℝ≥0∞).toReal)⁻¹ = (1 / 4 : ℝ) by norm_num] at h
    have hTop : (μ univ) ^ (1 / 4 : ℝ) * ENNReal.ofReal M ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)) ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hMeasure, ENNReal.toReal_ofReal hM, mul_comm] using
      ENNReal.toReal_mono hTop h
  have hQuarter : (b - a) ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) * q ^ (-(1 / 2) : ℝ) := by
    calc
      _ ≤ (T / q ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (sub_nonneg.mpr hab)
        ((le_div_iff₀ (pow_pos hq₀ _)).2 (by simpa only [mul_comm] using hWindow)) (by norm_num)
      _ = _ := by
        rw [Real.div_rpow hT (sq_nonneg q), ← Real.rpow_natCast, ← Real.rpow_mul hq₀.le, Nat.cast_ofNat,
          show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, Real.rpow_neg hq₀.le, div_eq_mul_inv]
  let f (t : ℝ) := realSobolevResidualPairing (R t)
  have hf : MemLp f (4 / 3) μ := hRLp.of_le
    ((realSobolevResidualPairing (F := C³)).continuous.comp_aestronglyMeasurable hRLp.aestronglyMeasurable)
    (Eventually.of_forall fun t => norm_realSobolevResidualPairing_apply_le (R t))
  have hfCap : (eLpNorm f (4 / 3) μ).toReal ≤ L * E :=
    (ENNReal.toReal_mono hRLp.eLpNorm_lt_top.ne (eLpNorm_mono_ae
      (Eventually.of_forall fun t => norm_realSobolevResidualPairing_apply_le (R t)))).trans hRCap
  obtain ⟨hi, hIntegral⟩ := integrable_and_abs_integral_energy_residual_le hf hTestLp
  have hLE : 0 ≤ L * E := ENNReal.toReal_nonneg.trans hfCap
  refine ⟨hRLp, hRCap, by simpa only [f, realSobolevResidualPairing_apply] using hi, ?_⟩
  have h := hIntegral.trans (mul_le_mul hfCap (hTestNorm.trans (mul_le_mul_of_nonneg_left hQuarter hM))
    ENNReal.toReal_nonneg hLE)
  simpa only [f, realSobolevResidualPairing_apply, mul_assoc] using h

end NavierStokes
