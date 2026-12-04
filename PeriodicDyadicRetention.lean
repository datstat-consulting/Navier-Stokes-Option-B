import PeriodicInternalConvection
import PeriodicDyadicSchur

/-!
# Regional estimates for periodic frame reanalysis

The reproducing kernel transfers a small coefficient mask on a buffer to a
bound on the whole buffered region, including the overlapping scale slices.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "μ" => periodicMultiscaleMeasure

/-- The projection obtained by synthesizing and then reanalyzing coefficients. -/
noncomputable def periodicDyadicCoefficientProjection : PeriodicMultiscaleL2 →L[ℂ] PeriodicMultiscaleL2 :=
  let V := periodicDyadicGaussianIsometry
  V.toContinuousLinearMap.comp (@ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
    periodicMeanZeroComplete _ V.toContinuousLinearMap)

/-- Weighted square norm of coefficients restricted to a measurable phase region. -/
noncomputable def periodicDyadicCoefficientPower (p : ℕ) (U : Set Phase) (F : Phase → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in U, ‖((periodicDyadicScale z.1 ^ p : ℝ) : ℂ) * F z‖ₑ ^ (2 : ℕ) ∂μ

private theorem measurable_periodicDyadicPhaseDistance : Measurable (Function.uncurry periodicDyadicPhaseDistance) := by
  let R (v : Phase × Phase) := periodicDyadicScale (min v.1.1 v.2.1)
  have hR : Measurable R :=
    (measurable_of_countable (fun kl : ℤ × ℤ => periodicDyadicScale (min kl.1 kl.2))).comp
      (measurable_fst.fst.prodMk measurable_snd.fst)
  have hx : Measurable (fun v : Phase × Phase => ‖v.1.2.1 - v.2.2.1‖) :=
    (measurable_fst.snd.fst.sub measurable_snd.snd.fst).norm
  have hq : Measurable (fun v : Phase × Phase => frequencyMagnitude (v.1.2.2 - v.2.2.2)) :=
    (measurable_of_countable frequencyMagnitude).comp (measurable_fst.snd.snd.sub measurable_snd.snd.snd)
  exact (hR.mul hx).add (hq.div hR)

private theorem scaleWeight_le_adjacent (p : ℕ) (k l : ℤ) (h : k ≤ l + 1) :
    periodicDyadicScale k ^ p ≤ (2 : ℝ) ^ p * periodicDyadicScale l ^ p := by
  have hscale : periodicDyadicScale k ≤ 2 * periodicDyadicScale l := by
    refine (periodicDyadicScale_mono h).trans_eq ?_
    unfold periodicDyadicScale
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (periodicDyadicScale_pos k).le hscale p

private theorem enorm_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal x := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

/-- Integrating a weighted coefficient function on a region is the square
    sum over the measurable sections of that region on each shell. -/
theorem periodicDyadicCoefficientPower_eq_tsum (p : ℕ) (U : Set Phase) (hU : MeasurableSet U)
    (F : Phase → ℂ) (hF : Measurable F) :
    periodicDyadicCoefficientPower p U F = ∑' k : ℤ,
      ENNReal.ofReal (periodicDyadicScale k ^ p) ^ (2 : ℕ) *
        ∫⁻ w in {w : PacketTorus × WaveVector | (k, w) ∈ U}, ‖F (k, w)‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure := by
  classical
  let D (z : Phase) := ‖((periodicDyadicScale z.1 ^ p : ℝ) : ℂ) * F z‖ₑ ^ (2 : ℕ)
  have hW : Measurable (fun z : Phase => ((periodicDyadicScale z.1 ^ p : ℝ) : ℂ)) :=
    (measurable_of_countable (fun k : ℤ => ((periodicDyadicScale k ^ p : ℝ) : ℂ))).comp measurable_fst
  have hD : Measurable D := (continuous_enorm.measurable.comp (hW.mul hF)).pow_const _
  change (∫⁻ z in U, D z ∂μ) = _
  rw [← lintegral_indicator hU D, periodicMultiscaleMeasure,
    lintegral_prod _ (hD.indicator hU).aemeasurable, lintegral_count]
  apply tsum_congr
  intro k
  let E : Set (PacketTorus × WaveVector) := {w | (k, w) ∈ U}
  have hE : MeasurableSet E := hU.preimage (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun w : PacketTorus × WaveVector => ‖F (k, w)‖ₑ ^ (2 : ℕ)) :=
    (continuous_enorm.measurable.comp (hF.comp (measurable_const.prodMk measurable_id))).pow_const _
  change _ = ENNReal.ofReal (periodicDyadicScale k ^ p) ^ (2 : ℕ) *
    ∫⁻ w in E, ‖F (k, w)‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure
  rw [← lintegral_indicator hE, ← lintegral_const_mul _ (hm.indicator hE)]
  apply lintegral_congr
  intro w
  by_cases hw : (k, w) ∈ U
  · have he : w ∈ E := hw
    simp only [Set.indicator_of_mem hw, Set.indicator_of_mem he, D, enorm_mul, mul_pow,
      enorm_ofReal_nonneg (pow_nonneg (periodicDyadicScale_pos k).le p)]
  · have he : w ∉ E := hw
    simp only [Set.indicator_of_notMem hw, Set.indicator_of_notMem he, mul_zero]

/-- The unrestricted weighted analysis power is bounded by the homogeneous
    Fourier Sobolev power, including all overlaps of the dyadic bands. -/
theorem periodicDyadicCoefficientPower_univ_analysis_le_modes (p : ℕ) (u : PeriodicMeanZeroL2) :
    periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry u) ≤
      ∑' n, ENNReal.ofReal (frequencyMagnitude n ^ p) ^ (2 : ℕ) * periodicModePower u n := by
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  let Y := periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand u
  have hY : Measurable Y := measurable_from_prod_countable_right fun k =>
    measurable_periodicPacketTransform (g k) (periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) u)
  have he : periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry u) =
      periodicDyadicCoefficientPower p univ Y := by
    unfold periodicDyadicCoefficientPower
    rw [Measure.restrict_univ]
    apply lintegral_congr_ae
    filter_upwards [coeFn_periodicMultiscaleIsometry g periodicDyadicBandModes periodicDyadicBand
      (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) u] with z hz
    rw [show periodicDyadicGaussianIsometry u z = Y z from hz]
  rw [he, periodicDyadicCoefficientPower_eq_tsum p univ MeasurableSet.univ Y hY]
  simp only [Set.mem_univ, Set.setOf_true, Measure.restrict_univ]
  have hp (n : WaveVector) :
      (∑' k : ℤ, periodicBandWeight (periodicDyadicBandModes k) (periodicDyadicBand k) n) ≤ 1 := by
    by_cases hn : n = 0
    · subst n
      have hz (k : ℤ) : periodicBandWeight (periodicDyadicBandModes k) (periodicDyadicBand k) 0 = 0 := by
        simp [periodicBandWeight, periodicDyadicBandModes_zero_notMem k]
      simp [hz]
    · rw [tsum_periodicDyadicBandWeight_eq_one hn]
  apply tsum_weighted_periodicMultiscaleTransform_power_le_modes g periodicDyadicBandModes periodicDyadicBand
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)) hp u
  intro k n hn
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (periodicDyadicScale_pos k).le
    (mem_periodicDyadicBandModes.mp hn).1.le p)) _

/-- A kernel applied to real-masked coefficients, in the centered packet
    convention at the output. -/
noncomputable def periodicDyadicKernelMaskedCoefficients (B : Phase → Phase → ℂ)
    (a : Phase → ℝ) (F : PeriodicMultiscaleL2) (z : Phase) : ℂ :=
  ∫ w, B z w * (UnitAddTorus.mFourier w.2.2 w.2.1 * ((a w : ℂ) * F w)) ∂μ

set_option maxHeartbeats 1500000 in
/-- Weighted regional estimate for a masked kernel supported on neighboring
    scales. The mask is small at the inputs within distance `L` of the
    whole output region, and the ratio of dyadic weights costs at most `2^p`. -/
theorem periodicDyadicCoefficientPower_kernel_mask_le (J : Phase → Phase → ℂ)
    (hJ : Measurable (Function.uncurry J)) (hsymm : ∀ z w, ‖J z w‖ = ‖J w z‖)
    (hgap_zero : ∀ z w, w.1 + 2 ≤ z.1 ∨ z.1 + 2 ≤ w.1 → J z w = 0)
    (m : ℕ) {C₀ C : ℝ} (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hfull : ∀ z : Phase, (∫⁻ w, ‖J z w‖ₑ ∂μ) ≤ ENNReal.ofReal C₀)
    (htail : ∀ (z : Phase) {L : ℝ}, 0 < L →
      (∫⁻ w in {w | L ≤ periodicDyadicPhaseDistance z w}, ‖J z w‖ₑ ∂μ) ≤ ENNReal.ofReal (C / L ^ m))
    (p : ℕ) (U : Set Phase) (_hU : MeasurableSet U) {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ)
    (a : Phase → ℝ) (ha₁ : ∀ w, |a w| ≤ 1)
    (hnear : ∀ z ∈ U, ∀ w, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 → periodicDyadicPhaseDistance z w < L → |a w| ≤ δ)
    (F : PeriodicMultiscaleL2) :
    periodicDyadicCoefficientPower p U (periodicDyadicKernelMaskedCoefficients J a F) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * (C₀ * δ + C / L ^ m)) ^ (2 : ℕ) * periodicDyadicCoefficientPower p univ F := by
  classical
  let W (z : Phase) := periodicDyadicScale z.1 ^ p
  let f (z : Phase) := (W z : ℂ) * F z
  have hW₀ (z : Phase) : 0 ≤ W z := pow_nonneg (periodicDyadicScale_pos _).le _
  have hWm : Measurable W := (measurable_of_countable (fun k : ℤ => periodicDyadicScale k ^ p)).comp measurable_fst
  have hf : Measurable f := (Complex.continuous_ofReal.measurable.comp hWm).mul (Lp.stronglyMeasurable F).measurable
  let K (z w : Phase) := ‖J z w‖ₑ
  let E (z : Phase) := {w : Phase | L ≤ periodicDyadicPhaseDistance z w}
  let H (z w : Phase) := ENNReal.ofReal ((2 : ℝ) ^ p) *
    (ENNReal.ofReal δ * K z w + (E z).indicator (K z) w)
  let B := (2 : ℝ) ^ p * (C₀ * δ + C / L ^ m)
  have hKm : Measurable (Function.uncurry K) := continuous_enorm.measurable.comp hJ
  have hfar : MeasurableSet {zw : Phase × Phase | L ≤ periodicDyadicPhaseDistance zw.1 zw.2} :=
    measurableSet_le (measurable_const (a := L)) measurable_periodicDyadicPhaseDistance
  have hHm : Measurable (Function.uncurry H) :=
    measurable_const.mul ((measurable_const.mul hKm).add (hKm.indicator hfar))
  have hrow (z : Phase) : (∫⁻ w, H z w ∂μ) ≤ ENNReal.ofReal B := by
    have hEz : MeasurableSet (E z) := by
      dsimp only [E]
      exact measurableSet_le (measurable_const (a := L)) (measurable_periodicDyadicPhaseDistance_right z)
    have hKz : Measurable (K z) := by
      change Measurable ((Function.uncurry K) ∘ (fun w : Phase => (z, w)))
      exact hKm.comp ((measurable_const (a := z)).prodMk measurable_id)
    have hconst : Measurable (fun w => ENNReal.ofReal δ * K z w) := measurable_const.mul hKz
    have hsum : Measurable (fun w => ENNReal.ofReal δ * K z w + (E z).indicator (K z) w) :=
      hconst.add (hKz.indicator hEz)
    change (∫⁻ w, ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal δ * K z w + (E z).indicator (K z) w) ∂μ) ≤ _
    rw [lintegral_const_mul _ hsum, lintegral_add_left hconst (fun w => (E z).indicator (K z) w),
      lintegral_const_mul _ hKz, lintegral_indicator hEz]
    calc
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal δ * ENNReal.ofReal C₀ + ENNReal.ofReal (C / L ^ m)) :=
        mul_le_mul_right (add_le_add (mul_le_mul_right (hfull z) _) (htail z hL)) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul hδ, mul_comm δ C₀, ← ENNReal.ofReal_add (mul_nonneg hC₀ hδ)
          (div_nonneg hC (pow_nonneg hL.le _)), ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ p)]
  have hcomm (z w : Phase) : K z w = K w z := by
    simpa only [ofReal_norm] using congrArg ENNReal.ofReal (hsymm z w)
  have hHcomm (z w : Phase) : H z w = H w z := by
    have hE : w ∈ E z ↔ z ∈ E w := by
      change L ≤ periodicDyadicPhaseDistance z w ↔ L ≤ periodicDyadicPhaseDistance w z
      rw [periodicDyadicPhaseDistance_comm z w]
    simp only [H, Set.indicator_apply, hcomm z w, hE]
  have hcol (w : Phase) : (∫⁻ z in U, H z w ∂μ) ≤ ENNReal.ofReal B := by
    calc
      _ ≤ ∫⁻ z, H z w ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ z, H w z ∂μ := lintegral_congr fun z => hHcomm z w
      _ ≤ _ := hrow w
  let χ (w : Phase) := UnitAddTorus.mFourier w.2.2 w.2.1
  have hχ (w : Phase) : ‖χ w‖ₑ = 1 := by
    rw [← ofReal_norm, show ‖χ w‖ = 1 from norm_periodicCharacter _ _, ENNReal.ofReal_one]
  let G (z w : Phase) := if z ∈ U then
    (W z : ℂ) * (J z w * (χ w * ((a w : ℂ) * F w))) else 0
  have hdom (z w : Phase) : ‖G z w‖ₑ ≤ H z w * ‖f w‖ₑ := by
    by_cases hz : z ∈ U
    · by_cases hgap : w.1 + 2 ≤ z.1 ∨ z.1 + 2 ≤ w.1
      · have hk : J z w = 0 := hgap_zero z w hgap
        simp [G, hz, hk]
      · have hzw : z.1 ≤ w.1 + 1 := by omega
        have hwz : w.1 ≤ z.1 + 1 := by omega
        have hw : W z ≤ (2 : ℝ) ^ p * W w := scaleWeight_le_adjacent p _ _ hzw
        have haK : ENNReal.ofReal |a w| * K z w ≤ ENNReal.ofReal δ * K z w + (E z).indicator (K z) w := by
          by_cases hfar' : w ∈ E z
          · rw [Set.indicator_of_mem hfar']
            exact ((mul_le_mul_left (ENNReal.ofReal_le_one.mpr (ha₁ w)) _).trans_eq (one_mul _)).trans (le_add_left le_rfl)
          · rw [Set.indicator_of_notMem hfar', add_zero]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hnear z hz w hzw hwz (lt_of_not_ge hfar'))) _
        have hA : ‖(a w : ℂ)‖ₑ = ENNReal.ofReal |a w| := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
        calc
          _ = (ENNReal.ofReal (W z) * (ENNReal.ofReal |a w| * K z w)) * ‖F w‖ₑ := by
            simp only [G, if_pos hz, enorm_mul, enorm_ofReal_nonneg (hW₀ z), hA, hχ, one_mul, K]
            ac_rfl
          _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ p * W w) *
              (ENNReal.ofReal δ * K z w + (E z).indicator (K z) w)) * ‖F w‖ₑ :=
            mul_le_mul_left (mul_le_mul' (ENNReal.ofReal_le_ofReal hw) haK) _
          _ = _ := by
            simp only [H, f, enorm_mul, enorm_ofReal_nonneg (hW₀ w), ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ p)]
            ac_rfl
    · simp [G, hz]
  calc
    _ = ∫⁻ z in U, ‖∫ w, G z w ∂μ‖ₑ ^ (2 : ℕ) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem _hU] with z hz
      change ‖(W z : ℂ) * periodicDyadicKernelMaskedCoefficients J a F z‖ₑ ^ (2 : ℕ) = _
      have he : (∫ w, G z w ∂μ) = (W z : ℂ) * periodicDyadicKernelMaskedCoefficients J a F z := by
        simpa only [G, if_pos hz, χ, periodicDyadicKernelMaskedCoefficients] using
          integral_const_mul (W z : ℂ) (fun w => J z w * (χ w * ((a w : ℂ) * F w)))
      rw [he]
    _ ≤ (ENNReal.ofReal B * ENNReal.ofReal B) * ∫⁻ w, ‖f w‖ₑ ^ (2 : ℕ) ∂μ := by
      letI : SFinite periodicMultiscaleMeasure := by unfold periodicMultiscaleMeasure; infer_instance
      exact lintegral_norm_kernel_operator_le (K := Function.uncurry H)
        hHm hf (Eventually.of_forall hrow) (Eventually.of_forall hcol) hdom
    _ = _ := by rw [pow_two, periodicDyadicCoefficientPower, Measure.restrict_univ]

set_option maxHeartbeats 700000 in
/-- Uniform weighted estimate for the actual scalar frame projection of
    a masked input. -/
theorem periodicDyadicCoefficientPower_projection_mask_le (m : ℕ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (p : ℕ) (U : Set Phase) (_hU : MeasurableSet U)
      {L δ : ℝ}, 0 < L → 0 ≤ δ →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ w, |a w| ≤ 1),
      (∀ z ∈ U, ∀ w, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → |a w| ≤ δ) →
      ∀ F : PeriodicMultiscaleL2,
        periodicDyadicCoefficientPower p U (periodicDyadicCoefficientProjection (realL2Multiplier a ha ha₁ F)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ p * (C₀ * δ + C / L ^ m)) ^ (2 : ℕ) *
            periodicDyadicCoefficientPower p univ F := by
  obtain ⟨C₀, hC₀, hfull⟩ := lintegral_periodicDyadicGaussianKernel_row_le
  obtain ⟨C, hC, htail⟩ := lintegral_periodicDyadicGaussianKernel_row_tail_le m
  refine ⟨C₀, hC₀, C, hC, ?_⟩
  intro p U hU L δ hL hδ a ha ha₁ hnear F
  let M := realL2Multiplier a ha ha₁ F
  let V := periodicDyadicGaussianIsometry
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  let u := (@ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
    periodicMeanZeroComplete _ V.toContinuousLinearMap) M
  have hrepr (z : Phase) :
      centeredPeriodicPacketTransform (g z.1) (periodicFourierBand (periodicDyadicBandModes z.1)
        (periodicDyadicBand z.1) u) z.2 = periodicDyadicKernelMaskedCoefficients periodicDyadicGaussianKernel a F z := by
    let χ (w : Phase) := UnitAddTorus.mFourier w.2.2 w.2.1
    calc
      _ = ∫ w, periodicDyadicGaussianKernel z w * (χ w * M w) ∂μ :=
        centeredPeriodicPacketTransform_multiscaleAdjoint_eq_integral g periodicDyadicBandModes periodicDyadicBand
          (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
          (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) z.1 z.2 (periodicDyadicBandModes_zero_notMem _) M
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [coeFn_realL2Multiplier ha ha₁ F] with w hw
        exact congrArg (fun v => periodicDyadicGaussianKernel z w * (χ w * v)) hw
  have hV : (V u : Phase → ℂ) =ᶠ[ae ((μ).restrict U)]
      periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand u :=
    (coeFn_periodicMultiscaleIsometry g periodicDyadicBandModes periodicDyadicBand
      (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) u).filter_mono (ae_mono Measure.restrict_le_self)
  calc
    _ = periodicDyadicCoefficientPower p U (periodicDyadicKernelMaskedCoefficients periodicDyadicGaussianKernel a F) := by
      unfold periodicDyadicCoefficientPower
      apply lintegral_congr_ae
      filter_upwards [hV] with z hv
      change ‖((periodicDyadicScale z.1 ^ p : ℝ) : ℂ) * V u z‖ₑ ^ (2 : ℕ) = _
      rw [hv, ← hrepr z, enorm_mul, enorm_mul, ← ofReal_norm (periodicMultiscaleTransform _ _ _ _ _),
        ← ofReal_norm (centeredPeriodicPacketTransform _ _ _), norm_centeredPeriodicPacketTransform]
      rfl
    _ ≤ _ := periodicDyadicCoefficientPower_kernel_mask_le periodicDyadicGaussianKernel
      measurable_periodicDyadicGaussianKernel norm_periodicDyadicGaussianKernel_comm
      (fun _ _ h => periodicDyadicMultiscaleKernel_eq_zero_of_scale_gap h) m hC₀ hC hfull htail
      p U hU hL hδ a ha₁ hnear F

set_option maxHeartbeats 600000 in
/-- Reanalysis of the complementary multiplier gives the coefficient
    difference for the actual identity-minus-localization operator. -/
theorem periodicDyadicCoefficientProjection_complement (a : Phase → ℝ) (ha : Measurable a)
    (ha₁ : ∀ z, |a z| ≤ 1) (hc : ∀ z, |1 - a z| ≤ 1) (u : PeriodicMeanZeroL2) :
    let V := periodicDyadicGaussianIsometry
    let Q := periodicMultiscaleAntiWick (fun k => periodicGaussianWindow (periodicDyadicScale k))
      periodicDyadicBandModes periodicDyadicBand
      (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) a ha ha₁
    periodicDyadicCoefficientProjection (realL2Multiplier (fun z => 1 - a z) (measurable_const.sub ha) hc (V u)) =
      V (u - Q u) := by
  intro V Q
  let F := V u
  let b (z : Phase) := 1 - a z
  let hb : Measurable b := measurable_const.sub ha
  have heq : realL2Multiplier b hb hc F = F - realL2Multiplier a ha ha₁ F := by
    apply Lp.ext
    filter_upwards [coeFn_realL2Multiplier hb hc F, coeFn_realL2Multiplier ha ha₁ F,
      Lp.coeFn_sub F (realL2Multiplier a ha ha₁ F)] with z hz hw hs
    rw [hz, hs]
    change (b z : ℂ) * F z = F z - realL2Multiplier a ha ha₁ F z
    rw [hw]
    change ((1 - a z : ℝ) : ℂ) * F z = F z - (a z : ℂ) * F z
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hid : periodicDyadicCoefficientProjection F = F := by
    let A := @ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
      periodicMeanZeroComplete _ V.toContinuousLinearMap
    have hA : A.comp V.toContinuousLinearMap = 1 :=
      @LinearIsometry.adjoint_comp_self ℂ _ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _
        periodicMeanZeroComplete _ _ _ V
    change V (A (V.toContinuousLinearMap u)) = V u
    rw [← ContinuousLinearMap.comp_apply, hA, ContinuousLinearMap.one_apply]
  change periodicDyadicCoefficientProjection (realL2Multiplier b hb hc F) = V (u - Q u)
  rw [heq, map_sub, hid, map_sub]
  rfl

set_option maxHeartbeats 1400000 in
/-- The actual paired soft union retains the core coefficients and
    suppresses exterior coefficients with an exponential mask error plus
    arbitrary-order leakage across the buffer. `N` counts both labels in
    the finite stage universe. -/
theorem periodicDyadicCoefficientPower_pairedSoftUnion_regions_le (m : ℕ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
      (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) {A L cIn cOut : ℝ}, ∀ hA : 0 ≤ A, 0 < L →
      ∀ {N : ℕ}, (∀ k ∈ K, ((H k).product (Finset.univ : Finset Bool)).card ≤ N) →
      ∀ (hρ : ∀ k ∈ K, ∀ i ∈ H k, Measurable (ρ k i)) (core exterior : Set Phase),
      MeasurableSet core → MeasurableSet exterior →
      (∀ z ∈ core, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ K ∧ ∃ i ∈ H w.1, ∃ b : Bool,
          ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) ≤ cIn * L) →
      (∀ z ∈ exterior, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ K → ∀ i ∈ H w.1, ∀ b : Bool,
          cOut * A + Real.log (2 + A * (N : ℝ)) ≤ ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) / L) →
      ∀ (p : ℕ) (u : PeriodicMeanZeroL2),
      let a := periodicPairedSoftUnionMask K H ρ A L
      let ha := periodicPairedSoftUnionMask_measurable K H ρ A L hρ
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K H ρ (L := L) hA
      let V := periodicDyadicGaussianIsometry
      let Q := periodicMultiscaleAntiWick (fun k => periodicGaussianWindow (periodicDyadicScale k))
        periodicDyadicBandModes periodicDyadicBand
        (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
        (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) a ha ha₁
      periodicDyadicCoefficientPower p core (V (u - Q u)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p * (C₀ * Real.exp (-(A * Real.exp (-cIn))) + C / L ^ m)) ^ (2 : ℕ) *
          periodicDyadicCoefficientPower p univ (V u) ∧
      periodicDyadicCoefficientPower p exterior (V (Q u)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ p * (C₀ * Real.exp (-cOut * A) + C / L ^ m)) ^ (2 : ℕ) *
          periodicDyadicCoefficientPower p univ (V u) := by
  obtain ⟨C₀, hC₀, C, hC, hproj⟩ := periodicDyadicCoefficientPower_projection_mask_le m
  refine ⟨C₀, hC₀, C, hC, ?_⟩
  intro ι K H ρ A L cIn cOut hA hL N hcount hρ core exterior hcore hexterior hinner houter p u a ha ha₁ V Q
  have hn (w : Phase) : 0 ≤ a w := (periodicPairedSoftUnionMask_bounds K H ρ hA w).1
  let b (w : Phase) := 1 - a w
  have hb : Measurable b := measurable_const.sub ha
  have hb₀ (w : Phase) : 0 ≤ b w := sub_nonneg.mpr ((le_abs_self _).trans (ha₁ w))
  have hb₁ (w : Phase) : |b w| ≤ 1 := (abs_of_nonneg (hb₀ w)).trans_le (sub_le_self _ (hn w))
  have hnearCore (z : Phase) (hz : z ∈ core) (w : Phase) (hzw : z.1 ≤ w.1 + 1) (hwz : w.1 ≤ z.1 + 1)
      (hd : periodicDyadicPhaseDistance z w < L) : |b w| ≤ Real.exp (-(A * Real.exp (-cIn))) := by
    obtain ⟨hk, i, hi, j, hj⟩ := hinner z hz w hzw hwz hd
    rw [abs_of_nonneg (hb₀ w)]
    exact one_sub_periodicPairedSoftUnionMask_le_core K H ρ hA hL w hk hi j hj
  have hnearExterior (z : Phase) (hz : z ∈ exterior) (w : Phase) (hzw : z.1 ≤ w.1 + 1) (hwz : w.1 ≤ z.1 + 1)
      (hd : periodicDyadicPhaseDistance z w < L) : |a w| ≤ Real.exp (-cOut * A) := by
    rw [abs_of_nonneg (hn w)]
    simpa only [neg_mul] using periodicPairedSoftUnionMask_le_exterior K H ρ hA w (hcount w.1) (houter z hz w hzw hwz hd)
  have hcompl := periodicDyadicCoefficientProjection_complement a ha ha₁ hb₁ u
  constructor
  · rw [← hcompl]
    exact hproj p core hcore hL (Real.exp_nonneg _) b hb hb₁ hnearCore (V u)
  · exact hproj p exterior hexterior hL (Real.exp_nonneg _) a ha ha₁ hnearExterior (V u)

end NavierStokes
