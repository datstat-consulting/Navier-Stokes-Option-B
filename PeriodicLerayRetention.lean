import PeriodicConvectionSynthesis
import PeriodicDyadicRetention
import PeriodicLerayKernel

/-!
# Reanalysis of the finite Leray localization

The outer Leray projection acts on the common Fourier modes of the analysis
and synthesis bands. In coefficients this gives one integral per matrix
entry of the Leray kernel.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "dyadicWindow" => fun k : ℤ => periodicGaussianWindow (periodicDyadicScale k)

/-- One mean-zero component of the actual localized finite-section velocity. -/
noncomputable def periodicLerayLocalizedSectionSignal (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (c : WaveVector → ComplexVelocity) (i : Fin 3) : PeriodicMeanZeroL2 :=
  ⟨periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E a ha ha₁ c n i),
    (mem_periodicMeanZero _).mpr (by rw [mFourierCoeff_periodicModeSynthesis, if_neg hE₀])⟩

set_option maxHeartbeats 900000 in
/-- The centered analysis of the finite Leray-localized section is the
    matrix kernel applied to the masked analysis of its input section. -/
theorem centeredPeriodicPacketTransform_lerayLocalized_eq_kernel_sum (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (hE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z, a (k, z) = 0) (c : WaveVector → ComplexVelocity) (i : Fin 3) (z : Phase) :
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c i
    centeredPeriodicPacketTransform (dyadicWindow z.1)
      (periodicFourierBand (periodicDyadicBandModes z.1) (periodicDyadicBand z.1) v) z.2 =
      ∑ j : Fin 3, periodicDyadicKernelMaskedCoefficients (periodicDyadicLerayKernel i j) a
        (periodicDyadicGaussianIsometry (f j)) z := by
  intro f v
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  let S := periodicDyadicBandModes
  let p := periodicDyadicBand
  let hg (k : ℤ) := lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)
  have hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1 :=
    fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn
  let V := periodicDyadicGaussianIsometry
  let M (j : Fin 3) := realL2Multiplier a ha ha₁ (V (f j))
  let U (j : Fin 3) := (@ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMultiscaleL2 _ _ _ _ _
    periodicMeanZeroComplete _ V.toContinuousLinearMap) (M j)
  let q (j : Fin 3) := periodicAnnularLeraySymbol i j z.1
  have hU (j : Fin 3) : (U j : PeriodicSignalL2) = periodicDyadicAmbientAntiWick a ha ha₁ (f j) :=
    (periodicAmbientAntiWick_apply_meanZero g S p hg hp a ha ha₁ (f j)).symm
  have hzero (j : Fin 3) (n : WaveVector) (hn : n ∉ E) :
      UnitAddTorus.mFourierCoeff (U j : PeriodicSignalL2) n = 0 :=
    mFourierCoeff_periodicMultiscaleAntiWick_eq_zero g S p hg hp a ha ha₁ (↑K : Set ℤ) haK (f j) n
      (fun k hk he => hn (hE k hk he))
  have hmode (n : WaveVector) : periodicDyadicLerayLocalizedModes E a ha ha₁ c n =
      lerayMode n (fun j => UnitAddTorus.mFourierCoeff (U j : PeriodicSignalL2) n) := by
    rw [periodicDyadicLerayLocalizedModes_eq_full K E hE a ha ha₁ haK c]
    congr 1
    funext j
    rw [hU j]
    rfl
  have hband : periodicFourierBand (S z.1) (p z.1) v =
      ∑ j : Fin 3, periodicFourierBand (S z.1) (q j) (U j : PeriodicSignalL2) := by
    apply UnitAddTorus.mFourierBasis.repr.injective
    apply lp.ext
    funext n
    simp only [UnitAddTorus.mFourierBasis_repr]
    have hs : UnitAddTorus.mFourierCoeff
        (∑ j : Fin 3, periodicFourierBand (S z.1) (q j) (U j : PeriodicSignalL2) : PeriodicSignalL2) n =
        ∑ j : Fin 3, UnitAddTorus.mFourierCoeff (periodicFourierBand (S z.1) (q j) (U j : PeriodicSignalL2)) n := by
      simp only [mFourierCoeff_eq_inner_basis, inner_sum]
    rw [hs]
    simp only [mFourierCoeff_periodicFourierBand]
    by_cases hn : n ∈ S z.1
    · simp only [if_pos hn]
      change (p z.1 n : ℂ) * UnitAddTorus.mFourierCoeff
        (periodicModeSynthesis E (fun r => periodicDyadicLerayLocalizedModes E a ha ha₁ c r i)) n = _
      rw [mFourierCoeff_periodicModeSynthesis]
      by_cases he : n ∈ E
      · rw [if_pos he, hmode]
        exact (periodicAnnularLeraySymbol_apply i z.1 n (fun j => UnitAddTorus.mFourierCoeff (U j : PeriodicSignalL2) n)).symm
      · simp only [if_neg he, hzero _ n he, mul_zero, Finset.sum_const_zero]
    · simp only [if_neg hn, Finset.sum_const_zero]
  calc
    _ = ∑ j : Fin 3, centeredPeriodicPacketTransform (g z.1) (periodicFourierBand (S z.1) (q j) (U j)) z.2 := by
      change centeredPeriodicPacketTransform (g z.1) (periodicFourierBand (S z.1) (p z.1) v) z.2 = _
      rw [hband]
      simp only [centeredPeriodicPacketTransform_eq_inner_atom, inner_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      let χ (w : Phase) := UnitAddTorus.mFourier w.2.2 w.2.1
      calc
        _ = ∫ w, periodicDyadicLerayKernel i j z w * (χ w * M j w) ∂periodicMultiscaleMeasure :=
          centeredPeriodicPacketTransform_multiscaleAdjoint_band_eq_integral g S p hg hp (g z.1) (S z.1) (q j)
            z.2 (periodicDyadicBandModes_zero_notMem z.1) (M j)
        _ = _ := by
          unfold periodicDyadicKernelMaskedCoefficients
          apply integral_congr_ae
          filter_upwards [coeFn_realL2Multiplier ha ha₁ (V (f j))] with w hw
          exact congrArg (fun y => periodicDyadicLerayKernel i j z w * (χ w * y)) hw

private theorem measurable_kernelMaskedCoefficients (J : Phase → Phase → ℂ)
    (hJ : Measurable (Function.uncurry J)) (a : Phase → ℝ) (ha : Measurable a) (F : PeriodicMultiscaleL2) :
    Measurable (periodicDyadicKernelMaskedCoefficients J a F) := by
  letI : SFinite periodicMultiscaleMeasure := by unfold periodicMultiscaleMeasure; infer_instance
  let χ (w : Phase) := UnitAddTorus.mFourier w.2.2 w.2.1
  have hχ : Measurable χ := by
    have h : Measurable (fun v : PacketTorus × WaveVector => UnitAddTorus.mFourier v.2 v.1) :=
      measurable_from_prod_countable_left fun n => (UnitAddTorus.mFourier n).continuous.measurable
    exact h.comp measurable_snd
  have hF : Measurable (fun w : Phase => (a w : ℂ) * F w) :=
    (Complex.continuous_ofReal.measurable.comp ha).mul (Lp.stronglyMeasurable F).measurable
  have hG : Measurable (fun v : Phase × Phase => J v.1 v.2 * (χ v.2 * ((a v.2 : ℂ) * F v.2))) :=
    hJ.mul ((hχ.mul hF).comp measurable_snd)
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := periodicMultiscaleMeasure)).measurable

private theorem periodicDyadicCoefficientPower_sum_le (p : ℕ) (U : Set Phase)
    (F : Fin 3 → Phase → ℂ) (hF : ∀ j, Measurable (F j)) :
    periodicDyadicCoefficientPower p U (fun z => ∑ j : Fin 3, F j z) ≤
      3 * ∑ j : Fin 3, periodicDyadicCoefficientPower p U (F j) := by
  let W (z : Phase) : ℂ := ((periodicDyadicScale z.1 ^ p : ℝ) : ℂ)
  let Z (j : Fin 3) (z : Phase) := ‖W z * F j z‖ₑ ^ (2 : ℕ)
  have hW : Measurable W :=
    (measurable_of_countable (fun k : ℤ => ((periodicDyadicScale k ^ p : ℝ) : ℂ))).comp measurable_fst
  have hZ (j : Fin 3) : Measurable (Z j) := (continuous_enorm.measurable.comp (hW.mul (hF j))).pow_const _
  change (∫⁻ z in U, ‖W z * ∑ j : Fin 3, F j z‖ₑ ^ (2 : ℕ) ∂periodicMultiscaleMeasure) ≤ _
  calc
    _ ≤ ∫⁻ z in U, (3 : ℝ≥0∞) * ∑ j : Fin 3, Z j z ∂periodicMultiscaleMeasure := by
      apply lintegral_mono
      intro z
      have hn : ‖W z * ∑ j : Fin 3, F j z‖ ≤ ∑ j : Fin 3, ‖W z * F j z‖ := by
        rw [Finset.mul_sum]
        exact norm_sum_le _ _
      have hc : (∑ j : Fin 3, ‖W z * F j z‖) ^ 2 ≤ 3 * ∑ j : Fin 3, ‖W z * F j z‖ ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) (fun _ => (1 : ℝ)) (fun j => ‖W z * F j z‖)
      calc
        _ = ENNReal.ofReal (‖W z * ∑ j : Fin 3, F j z‖ ^ 2) := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        _ ≤ ENNReal.ofReal (3 * ∑ j : Fin 3, ‖W z * F j z‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hn _).trans hc)
        _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
          rw [show ENNReal.ofReal (3 : ℝ) = 3 by norm_num]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by
            change ENNReal.ofReal (‖W z * F j z‖ ^ 2) = ‖W z * F j z‖ₑ ^ (2 : ℕ)
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = _ := by
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun j _ => hZ j), lintegral_finset_sum _ (fun j _ => hZ j)]
      rfl

set_option maxHeartbeats 1200000 in
/-- A bounded mask small near a region yields a regional coefficient bound
    after the outer Leray projection. The three input components are
    controlled by the same kernel constants. -/
theorem periodicDyadicCoefficientPower_lerayLocalized_mask_le (m : ℕ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (p : ℕ) (K : Finset ℤ) (E : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      ∀ (U : Set Phase) (_hU : MeasurableSet U) {L δ : ℝ}, 0 < L → 0 ≤ δ →
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k ∉ K, ∀ z, a (k, z) = 0) →
      (∀ z ∈ U, ∀ w, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 → periodicDyadicPhaseDistance z w < L → |a w| ≤ δ) →
      ∀ (c : WaveVector → ComplexVelocity) (i : Fin 3),
      let f := periodicSolenoidalSectionSignal E hE₀ c
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c i
      periodicDyadicCoefficientPower p U (periodicDyadicGaussianIsometry v) ≤
        3 * ENNReal.ofReal ((2 : ℝ) ^ p * (C₀ * δ + C / L ^ m)) ^ (2 : ℕ) *
          ∑ j : Fin 3, periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (f j)) := by
  choose R₀ hR₀ hrow using lintegral_periodicDyadicLerayKernel_row_le
  have hExists (i j : Fin 3) := lintegral_periodicDyadicLerayKernel_row_tail_le i j m
  choose R hR htail using hExists
  let C₀ := ∑ i : Fin 3, ∑ j : Fin 3, R₀ i j
  let C := ∑ i : Fin 3, ∑ j : Fin 3, R i j
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hR₀ i j
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hR i j
  refine ⟨C₀, hC₀, C, hC, ?_⟩
  intro p K E hE₀ hE U hU L δ hL hδ a ha ha₁ haK hnear c i f v
  let V := periodicDyadicGaussianIsometry
  let F (j : Fin 3) := periodicDyadicKernelMaskedCoefficients (periodicDyadicLerayKernel i j) a (V (f j))
  let B := ENNReal.ofReal ((2 : ℝ) ^ p * (C₀ * δ + C / L ^ m)) ^ (2 : ℕ)
  have hF (j : Fin 3) : Measurable (F j) := measurable_kernelMaskedCoefficients _
    (measurable_periodicDyadicLerayKernel i j) a ha (V (f j))
  have hentry (j : Fin 3) : periodicDyadicCoefficientPower p U (F j) ≤
      B * periodicDyadicCoefficientPower p univ (V (f j)) := by
    have hle₀ : R₀ i j ≤ C₀ :=
      (Finset.single_le_sum (fun l _ => hR₀ i l) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hR₀ k l) (Finset.mem_univ i))
    have hle : R i j ≤ C :=
      (Finset.single_le_sum (fun l _ => hR i l) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hR k l) (Finset.mem_univ i))
    apply periodicDyadicCoefficientPower_kernel_mask_le (periodicDyadicLerayKernel i j)
      (measurable_periodicDyadicLerayKernel i j) (norm_periodicDyadicLerayKernel_comm i j)
      (fun _ _ h => periodicDyadicLerayKernel_eq_zero_of_scale_gap i j h) m hC₀ hC
      (fun z => (hrow i j z).trans (ENNReal.ofReal_le_ofReal hle₀)) ?_ p U hU hL hδ a ha₁ hnear (V (f j))
    intro z l hl
    exact (htail i j z hl).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hle (pow_nonneg hl.le _)))
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  have hV : (V v : Phase → ℂ) =ᶠ[ae (periodicMultiscaleMeasure.restrict U)]
      periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand v :=
    (coeFn_periodicMultiscaleIsometry g periodicDyadicBandModes periodicDyadicBand
      (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) v).filter_mono (ae_mono Measure.restrict_le_self)
  calc
    _ = periodicDyadicCoefficientPower p U (fun z => ∑ j : Fin 3, F j z) := by
      unfold periodicDyadicCoefficientPower
      apply lintegral_congr_ae
      filter_upwards [hV] with z hz
      have hcenter : centeredPeriodicPacketTransform (g z.1) (periodicFourierBand (periodicDyadicBandModes z.1)
          (periodicDyadicBand z.1) v) z.2 = ∑ j : Fin 3, F j z :=
        centeredPeriodicPacketTransform_lerayLocalized_eq_kernel_sum K E hE₀ hE a ha ha₁ haK c i z
      rw [hz, ← hcenter, enorm_mul, enorm_mul, ← ofReal_norm (periodicMultiscaleTransform _ _ _ _ _),
        ← ofReal_norm (centeredPeriodicPacketTransform _ _ _), norm_centeredPeriodicPacketTransform]
      rfl
    _ ≤ 3 * ∑ j : Fin 3, periodicDyadicCoefficientPower p U (F j) := periodicDyadicCoefficientPower_sum_le p U F hF
    _ ≤ 3 * ∑ j : Fin 3, B * periodicDyadicCoefficientPower p univ (V (f j)) :=
      mul_le_mul_right (Finset.sum_le_sum fun j _ => hentry j) _
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- For the padded finite Fourier section, synthesizing with the residual
    mask yields the actual difference of the velocity and its Leray
    localization, in each component. -/
theorem periodicLerayLocalizedSectionSignal_residual_eq_sub (K : Finset ℤ) (E D : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (hDE : D ⊆ E)
    (hcover : ∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K)
    (a : Phase → ℝ) (ha : Measurable a) (ha₀ : ∀ z, 0 ≤ a z) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z, a (k, z) = 0)
    (c : WaveVector → ComplexVelocity) (hc : ∀ n ∉ D, c n = 0) (hsol : ∀ n, waveDot n (c n) = 0) (i : Fin 3) :
    let b := periodicDyadicResidualMask K a
    let hb := (measurable_periodicDyadicScaleIndicator K).sub ha
    let hb₁ (z : Phase) : |b z| ≤ 1 :=
      (abs_of_nonneg (periodicDyadicResidualMask_bounds K a ha₀ ha₁ haK z).1).trans_le
        (periodicDyadicResidualMask_bounds K a ha₀ ha₁ haK z).2
    periodicLerayLocalizedSectionSignal E hE₀ b hb hb₁ c i =
      periodicSolenoidalSectionSignal E hE₀ c i - periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c i := by
  intro b hb hb₁
  have hmode (n : WaveVector) : periodicDyadicLerayLocalizedModes E b hb hb₁ c n =
      c n - periodicDyadicLerayLocalizedModes E a ha ha₁ c n :=
    periodicDyadicLerayLocalizedModes_residual_eq_sub K E D hE₀ hDE hcover a ha ha₀ ha₁ haK c hc hsol n
  have hself (n : WaveVector) : lerayMode n (c n) = c n := lerayMode_of_solenoidal (hsol n)
  apply Subtype.ext
  change periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E b hb hb₁ c n i) =
    periodicModeSynthesis E (fun n => lerayMode n (c n) i) -
      periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E a ha ha₁ c n i)
  simp only [periodicModeSynthesis, hmode, hself, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

set_option maxHeartbeats 850000 in
/-- The two regional estimates for the actual projected velocity and its
    actual residual. Only active input shells contribute, so smallness
    of the residual mask is required on those shells in the core buffer. -/
theorem periodicDyadicCoefficientPower_lerayLocalized_regions_le (m : ℕ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (p : ℕ) (K : Finset ℤ) (E D : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), D ⊆ E → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      (∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) →
      ∀ (core exterior : Set Phase), MeasurableSet core → MeasurableSet exterior →
      ∀ {L δIn δOut : ℝ}, 0 < L → 0 ≤ δIn → 0 ≤ δOut →
      ∀ (a : Phase → ℝ) (ha : Measurable a), (∀ z, 0 ≤ a z) → ∀ ha₁ : ∀ z, |a z| ≤ 1,
      (∀ k ∉ K, ∀ z, a (k, z) = 0) →
      (∀ z ∈ core, ∀ w, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 → periodicDyadicPhaseDistance z w < L →
        w.1 ∈ K → 1 - a w ≤ δIn) →
      (∀ z ∈ exterior, ∀ w, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 → periodicDyadicPhaseDistance z w < L → a w ≤ δOut) →
      ∀ c : WaveVector → ComplexVelocity, (∀ n ∉ D, c n = 0) → (∀ n, waveDot n (c n) = 0) → ∀ i : Fin 3,
      let f := periodicSolenoidalSectionSignal E hE₀ c
      let V := periodicDyadicGaussianIsometry
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c i
      let total := ∑ j : Fin 3, periodicDyadicCoefficientPower p univ (V (f j))
      let factor (δ : ℝ) := 3 * ENNReal.ofReal ((2 : ℝ) ^ p * (C₀ * δ + C / L ^ m)) ^ (2 : ℕ)
      periodicDyadicCoefficientPower p core (V (f i - v)) ≤ factor δIn * total ∧
        periodicDyadicCoefficientPower p exterior (V v) ≤ factor δOut * total := by
  obtain ⟨C₀, hC₀, C, hC, hmask⟩ := periodicDyadicCoefficientPower_lerayLocalized_mask_le m
  refine ⟨C₀, hC₀, C, hC, ?_⟩
  intro p K E D hE₀ hDE hE hcover core exterior hcore hexterior L δIn δOut hL hδIn hδOut
    a ha ha₀ ha₁ haK hnearCore hnearExterior c hc hsol i f V v total factor
  let b := periodicDyadicResidualMask K a
  let hb := (measurable_periodicDyadicScaleIndicator K).sub ha
  have hb₁ (z : Phase) : |b z| ≤ 1 :=
    (abs_of_nonneg (periodicDyadicResidualMask_bounds K a ha₀ ha₁ haK z).1).trans_le
      (periodicDyadicResidualMask_bounds K a ha₀ ha₁ haK z).2
  have hbK (k : ℤ) (hk : k ∉ K) (z : PacketTorus × WaveVector) : b (k, z) = 0 := by
    simp [b, periodicDyadicResidualMask, periodicDyadicScaleIndicator, hk, haK k hk z]
  have hnearIn (z : Phase) (hz : z ∈ core) (w : Phase) (hzw : z.1 ≤ w.1 + 1) (hwz : w.1 ≤ z.1 + 1)
      (hd : periodicDyadicPhaseDistance z w < L) : |b w| ≤ δIn := by
    rw [abs_of_nonneg (periodicDyadicResidualMask_bounds K a ha₀ ha₁ haK w).1]
    by_cases hw : w.1 ∈ K
    · simpa only [b, periodicDyadicResidualMask, periodicDyadicScaleIndicator, if_pos hw] using hnearCore z hz w hzw hwz hd hw
    · change b w ≤ δIn
      rw [show b w = 0 from hbK w.1 hw w.2]
      exact hδIn
  have hnearOut (z : Phase) (hz : z ∈ exterior) (w : Phase) (hzw : z.1 ≤ w.1 + 1) (hwz : w.1 ≤ z.1 + 1)
      (hd : periodicDyadicPhaseDistance z w < L) : |a w| ≤ δOut :=
    (abs_of_nonneg (ha₀ w)).trans_le (hnearExterior z hz w hzw hwz hd)
  refine ⟨?_, hmask p K E hE₀ hE exterior hexterior hL hδOut a ha ha₁ haK hnearOut c i⟩
  have hres : periodicLerayLocalizedSectionSignal E hE₀ b hb hb₁ c i = f i - v :=
    periodicLerayLocalizedSectionSignal_residual_eq_sub K E D hE₀ hDE hcover a ha ha₀ ha₁ haK c hc hsol i
  rw [← hres]
  exact hmask p K E hE₀ hE core hcore hL hδIn b hb hb₁ hbK hnearIn c i

set_option maxHeartbeats 1000000 in
/-- The paired recurrent mask gives exponential core deficit and exterior
    suppression, plus the Schur tail, for the actual projected finite
    section. The label count enters only through the logarithmic buffer. -/
theorem periodicDyadicCoefficientPower_pairedLerayLocalized_regions_le (m : ℕ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {ι : Type*} (p : ℕ) (K : Finset ℤ) (E D : Finset WaveVector)
      (hE₀ : (0 : WaveVector) ∉ E), D ⊆ E → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      (∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) →
      ∀ (H : ℤ → Finset ι) (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ)
      {A L cIn cOut : ℝ}, ∀ hA : 0 ≤ A, 0 < L → ∀ {N : ℕ},
      (∀ k ∈ K, ((H k).product (Finset.univ : Finset Bool)).card ≤ N) →
      ∀ (hρ : ∀ k ∈ K, ∀ i ∈ H k, Measurable (ρ k i)) (core exterior : Set Phase),
      MeasurableSet core → MeasurableSet exterior →
      (∀ z ∈ core, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ K → ∃ i ∈ H w.1, ∃ b : Bool,
          ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) ≤ cIn * L) →
      (∀ z ∈ exterior, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ K → ∀ i ∈ H w.1, ∀ b : Bool,
          cOut * A + Real.log (2 + A * (N : ℝ)) ≤ ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) / L) →
      ∀ c : WaveVector → ComplexVelocity, (∀ n ∉ D, c n = 0) → (∀ n, waveDot n (c n) = 0) → ∀ i : Fin 3,
      let a := periodicPairedSoftUnionMask K H ρ A L
      let ha := periodicPairedSoftUnionMask_measurable K H ρ A L hρ
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K H ρ (L := L) hA
      let f := periodicSolenoidalSectionSignal E hE₀ c
      let V := periodicDyadicGaussianIsometry
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c i
      let total := ∑ j : Fin 3, periodicDyadicCoefficientPower p univ (V (f j))
      let factor (δ : ℝ) := 3 * ENNReal.ofReal ((2 : ℝ) ^ p * (C₀ * δ + C / L ^ m)) ^ (2 : ℕ)
      periodicDyadicCoefficientPower p core (V (f i - v)) ≤ factor (Real.exp (-(A * Real.exp (-cIn)))) * total ∧
        periodicDyadicCoefficientPower p exterior (V v) ≤ factor (Real.exp (-(cOut * A))) * total := by
  obtain ⟨C₀, hC₀, C, hC, hreg⟩ := periodicDyadicCoefficientPower_lerayLocalized_regions_le m
  refine ⟨C₀, hC₀, C, hC, ?_⟩
  intro ι p K E D hE₀ hDE hE hcover H ρ A L cIn cOut hA hL N hcount hρ core exterior hcore hexterior
    hinner houter c hc hsol i a ha ha₁ f V v total factor
  have ha₀ (w : Phase) : 0 ≤ a w := (periodicPairedSoftUnionMask_bounds K H ρ hA w).1
  have haK (k : ℤ) (hk : k ∉ K) (z : PacketTorus × WaveVector) : a (k, z) = 0 := if_neg hk
  have hin (z : Phase) (hz : z ∈ core) (w : Phase) (hz₁ : z.1 ≤ w.1 + 1) (hw₁ : w.1 ≤ z.1 + 1)
      (hd : periodicDyadicPhaseDistance z w < L) (hk : w.1 ∈ K) : 1 - a w ≤ Real.exp (-(A * Real.exp (-cIn))) := by
    obtain ⟨j, hj, b, hb⟩ := hinner z hz w hz₁ hw₁ hd hk
    exact one_sub_periodicPairedSoftUnionMask_le_core K H ρ hA hL w hk hj b hb
  have hout (z : Phase) (hz : z ∈ exterior) (w : Phase) (hz₁ : z.1 ≤ w.1 + 1) (hw₁ : w.1 ≤ z.1 + 1)
      (hd : periodicDyadicPhaseDistance z w < L) : a w ≤ Real.exp (-(cOut * A)) :=
    periodicPairedSoftUnionMask_le_exterior K H ρ hA w (hcount w.1) (houter z hz w hz₁ hw₁ hd)
  exact hreg p K E D hE₀ hDE hE hcover core exterior hcore hexterior hL (Real.exp_nonneg _) (Real.exp_nonneg _)
    a ha ha₀ ha₁ haK hin hout c hc hsol i

end NavierStokes
