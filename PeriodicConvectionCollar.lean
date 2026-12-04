import PeriodicConvectionTail
import PeriodicDyadicRetention

/-!
# Regional bounds for signed convection

An interaction supported on a phase region can be estimated using the
coefficient norms restricted to that region in each of its three slots.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

/-- The rescaled shell coefficient square sum is bounded by the homogeneous
    Sobolev square sum of the finite Fourier section. -/
theorem sum_periodicDyadicWeightedCoefficient_norm_sq_le (S : Finset ℤ) (D : Finset WaveVector)
    (c : WaveVector → ℂ) (p : ℕ) :
    ∑ k ∈ S, (periodicDyadicScale k ^ p *
      ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖) ^ 2 ≤
      ∑ n ∈ D, (frequencyMagnitude n ^ p * ‖c n‖) ^ 2 := by
  classical
  let f := periodicModeSynthesis D c
  let b := periodicDyadicBand
  have hweight (n : WaveVector) : ∑ k ∈ S, b k n ^ 2 ≤ 1 := by
    by_cases hn : n = 0
    · subst n
      have hzero (k : ℤ) : b k 0 = 0 :=
        periodicDyadicBand_eq_zero_of_notMem (periodicDyadicBandModes_zero_notMem k)
      simp only [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_le_one]
    · have hs : (∑' k : ℤ, ENNReal.ofReal (b k n ^ 2)) = 1 := by
        simpa only [periodicBandWeight_periodicDyadicBand_eq] using tsum_periodicDyadicBandWeight_eq_one hn
      apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg (b k n)), ENNReal.ofReal_one, ← hs]
      exact ENNReal.sum_le_tsum _
  have hnorm (k : ℤ) : ‖periodicDyadicUnmaskedShellCoefficients k f‖ ^ 2 =
      ∑ n ∈ D, b k n ^ 2 * ‖c n‖ ^ 2 := by
    unfold periodicDyadicUnmaskedShellCoefficients
    rw [LinearIsometry.norm_map, periodicFourierBand, norm_sq_periodicModeSynthesis]
    calc
      _ = ∑ n ∈ periodicDyadicBandModes k, if n ∈ D then b k n ^ 2 * ‖c n‖ ^ 2 else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        dsimp only [f, b]
        rw [mFourierCoeff_periodicModeSynthesis]
        split_ifs with hn
        · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · simp
      _ = ∑ n ∈ (periodicDyadicBandModes k).filter (· ∈ D), b k n ^ 2 * ‖c n‖ ^ 2 :=
        (Finset.sum_filter ..).symm
      _ = _ := by
        apply Finset.sum_subset (fun n hn => (Finset.mem_filter.mp hn).2)
        intro n hn hn'
        have hnot : n ∉ periodicDyadicBandModes k := fun h => hn' (Finset.mem_filter.mpr ⟨h, hn⟩)
        have hzero : b k n = 0 := periodicDyadicBand_eq_zero_of_notMem hnot
        simp [hzero]
  have hterm (k : ℤ) (n : WaveVector) :
      (periodicDyadicScale k ^ p) ^ 2 * (b k n ^ 2 * ‖c n‖ ^ 2) ≤
        b k n ^ 2 * (frequencyMagnitude n ^ p * ‖c n‖) ^ 2 := by
    by_cases hn : n ∈ periodicDyadicBandModes k
    · have hb : periodicDyadicScale k ^ p ≤ frequencyMagnitude n ^ p :=
        pow_le_pow_left₀ (periodicDyadicScale_pos k).le (mem_periodicDyadicBandModes.mp hn).1.le p
      have hsq : (periodicDyadicScale k ^ p) ^ 2 ≤ (frequencyMagnitude n ^ p) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (periodicDyadicScale_pos k).le p) hb 2
      calc
        _ ≤ (frequencyMagnitude n ^ p) ^ 2 * (b k n ^ 2 * ‖c n‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = _ := by ring
    · have hzero : b k n = 0 := periodicDyadicBand_eq_zero_of_notMem hn
      simp [hzero]
  calc
    _ = ∑ k ∈ S, ∑ n ∈ D, (periodicDyadicScale k ^ p) ^ 2 * (b k n ^ 2 * ‖c n‖ ^ 2) := by
      exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, hnorm k, Finset.mul_sum]
    _ ≤ ∑ k ∈ S, ∑ n ∈ D, b k n ^ 2 * (frequencyMagnitude n ^ p * ‖c n‖) ^ 2 :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun n _ => hterm k n
    _ = ∑ n ∈ D, (∑ k ∈ S, b k n ^ 2) * (frequencyMagnitude n ^ p * ‖c n‖) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => (Finset.sum_mul ..).symm
    _ ≤ _ := Finset.sum_le_sum fun n _ => mul_le_of_le_one_left (sq_nonneg _) (hweight n)

set_option maxHeartbeats 600000 in
/-- For unmasked analysis of finite Fourier data, the signed phase-tail
    estimate uses two homogeneous H² input norms and one L² output norm. -/
theorem norm_sum_periodicDyadicSelectedConvectionForm_fourier_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S₀ S₁ S₂ : Finset ℕ) (e : Fin 3 → ComplexVelocity)
      (D : Fin 3 → Finset WaveVector) (c : Fin 3 → WaveVector → ℂ) {L : ℝ}, 0 ≤ L →
      ∀ w : ℕ → ℕ → ℕ → PacketTriple → ℂ,
      (∀ (a b d : ℕ) (z : PacketTriple), ‖w a b d z‖ ≤ 1) →
      (∀ (a b d : ℕ) (z : PacketTriple),
        periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (d : ℤ) z.1 z.2.1 z.2.2 < L →
        w a b d z = 0) →
      let F (i : Fin 3) (k : ℕ) := periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis (D i) (c i))
      ‖∑ a ∈ S₀, ∑ b ∈ S₁, ∑ d ∈ S₂,
        periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (d : ℤ)] e ![F 0 a, F 1 b, F 2 d] (w a b d)‖ ≤
        (C / (1 + L) ^ m) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) *
          Real.sqrt (∑ n ∈ D 0, (frequencyMagnitude n ^ 2 * ‖c 0 n‖) ^ 2) *
          Real.sqrt (∑ n ∈ D 1, (frequencyMagnitude n ^ 2 * ‖c 1 n‖) ^ 2) *
          Real.sqrt (∑ n ∈ D 2, ‖c 2 n‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := norm_sum_periodicDyadicSelectedConvectionForm_le m
  refine ⟨C, hC, ?_⟩
  intro S₀ S₁ S₂ e D c L hL w hw htail F
  let castScale : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hnorm (S : Finset ℕ) (i : Fin 3) (p : ℕ) :
      (∑ k ∈ S, (((2 : ℝ) ^ k) ^ p * ‖F i k‖) ^ 2) ≤
        ∑ n ∈ D i, (frequencyMagnitude n ^ p * ‖c i n‖) ^ 2 := by
    simpa only [Finset.sum_map, castScale, Function.Embedding.coeFn_mk, periodicDyadicScale, zpow_natCast, F]
      using sum_periodicDyadicWeightedCoefficient_norm_sq_le (S.map castScale) (D i) (c i) p
  have hbound := h S₀ S₁ S₂ e F hL w hw htail
  have h₂ : Real.sqrt (∑ k ∈ S₂, ‖F 2 k‖ ^ 2) ≤ Real.sqrt (∑ n ∈ D 2, ‖c 2 n‖ ^ 2) := by
    simpa only [pow_zero, one_mul] using Real.sqrt_le_sqrt (hnorm S₂ 2 0)
  have hfactor : 0 ≤ (C / (1 + L) ^ m) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) := by positivity
  have hfirst := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hnorm S₀ 0 2)) hfactor
  have hsecond := mul_le_mul hfirst (Real.sqrt_le_sqrt (hnorm S₁ 1 2))
    (Real.sqrt_nonneg _) (mul_nonneg hfactor (Real.sqrt_nonneg _))
  exact hbound.trans (mul_le_mul hsecond h₂ (Real.sqrt_nonneg _)
    (mul_nonneg (mul_nonneg hfactor (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))

/-- Orthogonal restriction of a shell coefficient function to a measurable
    region in phase space. -/
noncomputable def periodicDyadicRestrictCoefficients (U : Set PacketPoint) (hU : MeasurableSet U)
    (F : PeriodicPhaseL2) : PeriodicPhaseL2 := by
  classical
  exact realL2Multiplier (U.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hU)
    (by intro z; rw [Set.indicator_apply]; split <;> norm_num) F

theorem norm_periodicDyadicRestrictCoefficients_le (U : Set PacketPoint) (hU : MeasurableSet U)
    (F : PeriodicPhaseL2) : ‖periodicDyadicRestrictCoefficients U hU F‖ ≤ ‖F‖ :=
  norm_realL2Multiplier_apply_le _ _ _

/-- Shell analysis restricted to the slice of a multiscale phase region. -/
noncomputable def periodicDyadicRegionalShellCoefficients (U : Set PeriodicFramePhase)
    (hU : MeasurableSet U) (k : ℤ) (u : PeriodicMeanZeroL2) : PeriodicPhaseL2 :=
  periodicDyadicRestrictCoefficients {z | (k, z) ∈ U}
    (hU.preimage (measurable_const.prodMk measurable_id)) (periodicDyadicUnmaskedShellCoefficients k u)

theorem enorm_sq_periodicDyadicRestrictCoefficients (U : Set PacketPoint) (hU : MeasurableSet U)
    (F : PeriodicPhaseL2) :
    ‖periodicDyadicRestrictCoefficients U hU F‖ₑ ^ (2 : ℕ) =
      ∫⁻ z in U, ‖F z‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure := by
  classical
  let a := U.indicator (fun _ => (1 : ℝ))
  have ha : Measurable a := measurable_const.indicator hU
  have ha₁ (z : PacketPoint) : |a z| ≤ 1 := by
    by_cases hz : z ∈ U <;> simp [a, hz]
  change ‖realL2Multiplier a ha ha₁ F‖ₑ ^ (2 : ℕ) = _
  rw [← lintegral_sq_periodicPhaseL2, ← lintegral_indicator hU]
  apply lintegral_congr_ae
  filter_upwards [coeFn_realL2Multiplier ha ha₁ F] with z hz
  change ‖realL2Multiplier a ha ha₁ F z‖ₑ ^ (2 : ℕ) = _
  rw [hz]
  by_cases h : z ∈ U <;> simp [a, h]

set_option maxHeartbeats 600000 in
/-- The restricted shell norms used by the convection estimate are
    controlled by the regional power of the actual multiscale analysis. -/
theorem ofReal_sum_periodicDyadicRestrictedCoefficient_norm_sq_le (p : ℕ) (S : Finset ℤ)
    (U : Set PeriodicFramePhase) (hU : MeasurableSet U) (u : PeriodicMeanZeroL2) :
    let Uₖ (k : ℤ) : Set PacketPoint := {z | (k, z) ∈ U}
    let hUₖ (k : ℤ) : MeasurableSet (Uₖ k) := hU.preimage (measurable_const.prodMk measurable_id)
    let F (k : ℤ) := periodicDyadicRestrictCoefficients (Uₖ k) (hUₖ k)
      (periodicDyadicUnmaskedShellCoefficients k u)
    ENNReal.ofReal (∑ k ∈ S, (periodicDyadicScale k ^ p * ‖F k‖) ^ 2) ≤
      periodicDyadicCoefficientPower p U (periodicDyadicGaussianIsometry u) := by
  intro Uₖ hUₖ F
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  let Y := periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand u
  have hY : Measurable Y := measurable_from_prod_countable_right fun k =>
    measurable_periodicPacketTransform (g k) (periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) u)
  have he : periodicDyadicCoefficientPower p U (periodicDyadicGaussianIsometry u) =
      periodicDyadicCoefficientPower p U Y := by
    unfold periodicDyadicCoefficientPower
    apply lintegral_congr_ae
    have h := (coeFn_periodicMultiscaleIsometry g periodicDyadicBandModes periodicDyadicBand
      (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) u).filter_mono (ae_mono (Measure.restrict_le_self (s := U)))
    filter_upwards [h] with z hz
    rw [show periodicDyadicGaussianIsometry u z = Y z from hz]
  have hterm (k : ℤ) : ‖F k‖ₑ ^ (2 : ℕ) = ∫⁻ z in Uₖ k, ‖Y (k, z)‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure := by
    change ‖periodicDyadicRestrictCoefficients (Uₖ k) (hUₖ k)
      (periodicDyadicUnmaskedShellCoefficients k u)‖ₑ ^ (2 : ℕ) = _
    rw [enorm_sq_periodicDyadicRestrictCoefficients]
    apply lintegral_congr_ae
    have h := (coeFn_periodicPacketIsometry (g k) (lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) u)).filter_mono
        (ae_mono (Measure.restrict_le_self (s := Uₖ k)))
    filter_upwards [h] with z hz
    rw [show periodicDyadicUnmaskedShellCoefficients k u z = Y (k, z) from hz]
  rw [he, periodicDyadicCoefficientPower_eq_tsum p U hU Y hY, ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
  refine le_trans ?_ (ENNReal.sum_le_tsum S)
  apply Finset.sum_le_sum
  intro k _
  have hR : 0 ≤ periodicDyadicScale k ^ p := pow_nonneg (periodicDyadicScale_pos k).le _
  rw [ENNReal.ofReal_pow (mul_nonneg hR (norm_nonneg _)), ENNReal.ofReal_mul hR, mul_pow, ofReal_norm, hterm]

theorem sqrt_sum_periodicDyadicRegionalShellCoefficient_norm_sq_le (p : ℕ) (S : Finset ℕ)
    (U : Set PeriodicFramePhase) (hU : MeasurableSet U) (u : PeriodicMeanZeroL2) {B : ℝ} (hB : 0 ≤ B)
    (hpow : periodicDyadicCoefficientPower p U (periodicDyadicGaussianIsometry u) ≤ ENNReal.ofReal (B ^ 2)) :
    Real.sqrt (∑ k ∈ S, (((2 : ℝ) ^ k) ^ p * ‖periodicDyadicRegionalShellCoefficients U hU (k : ℤ) u‖) ^ 2) ≤ B := by
  let castScale : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hs := ofReal_sum_periodicDyadicRestrictedCoefficient_norm_sq_le p (S.map castScale) U hU u
  simp only [Finset.sum_map, castScale, Function.Embedding.coeFn_mk, periodicDyadicScale] at hs
  exact (Real.sqrt_le_sqrt ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp (hs.trans hpow))).trans_eq
    (Real.sqrt_sq hB)

/-- Restrictions of the coefficients in each slot leave the signed
    integral unchanged on interactions supported in their product region. -/
theorem periodicDyadicSelectedConvectionForm_restrict (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (F : Fin 3 → PeriodicPhaseL2) (w : PacketTriple → ℂ)
    (U : Fin 3 → Set PacketPoint) (hU : ∀ i, MeasurableSet (U i))
    (hsupport : ∀ z, w z ≠ 0 → z.1 ∈ U 0 ∧ z.2.1 ∈ U 1 ∧ z.2.2 ∈ U 2) :
    periodicDyadicSelectedConvectionForm k e (fun i => periodicDyadicRestrictCoefficients (U i) (hU i) (F i)) w =
      periodicDyadicSelectedConvectionForm k e F w := by
  classical
  let a (i : Fin 3) := (U i).indicator (fun _ => (1 : ℝ))
  have ha (i : Fin 3) : Measurable (a i) := measurable_const.indicator (hU i)
  have ha₁ (i : Fin 3) (z : PacketPoint) : |a i z| ≤ 1 := by
    change |(U i).indicator (fun _ => (1 : ℝ)) z| ≤ 1
    rw [Set.indicator_apply]
    split <;> norm_num
  change periodicDyadicSelectedConvectionForm k e (fun i => realL2Multiplier (a i) (ha i) (ha₁ i) (F i)) w = _
  rw [periodicDyadicSelectedConvectionForm_realMultipliers]
  congr 1
  funext z
  by_cases hz : w z = 0
  · simp only [hz, zero_mul]
  · obtain ⟨h₀, h₁, h₂⟩ := hsupport z hz
    simp [a, h₀, h₁, h₂]

theorem periodicDyadicSelectedConvectionForm_regional_shells (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (u : Fin 3 → PeriodicMeanZeroL2) (w : PacketTriple → ℂ)
    (U : Fin 3 → Set PeriodicFramePhase) (hU : ∀ i, MeasurableSet (U i))
    (hsupport : ∀ z, w z ≠ 0 → (k 0, z.1) ∈ U 0 ∧ (k 1, z.2.1) ∈ U 1 ∧ (k 2, z.2.2) ∈ U 2) :
    periodicDyadicSelectedConvectionForm k e
        (fun i => periodicDyadicRegionalShellCoefficients (U i) (hU i) (k i) (u i)) w =
      periodicDyadicSelectedConvectionForm k e (fun i => periodicDyadicUnmaskedShellCoefficients (k i) (u i)) w :=
  periodicDyadicSelectedConvectionForm_restrict k e _ w (fun i => {z | (k i, z) ∈ U i})
    (fun i => (hU i).preimage (measurable_const.prodMk measurable_id)) hsupport

/-- The all-order signed tail estimate also holds with measured coefficient
    norms on the supporting regions. At threshold zero it gives the same
    bound for the interactions in the complete input or output regions. -/
theorem norm_sum_periodicDyadicSelectedConvectionForm_restricted_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S₀ S₁ S₂ : Finset ℕ) (e : Fin 3 → ComplexVelocity)
      (F : Fin 3 → ℕ → PeriodicPhaseL2) (U : Fin 3 → ℕ → Set PacketPoint)
      (hU : ∀ i n, MeasurableSet (U i n)) {L : ℝ}, 0 ≤ L →
      ∀ w : ℕ → ℕ → ℕ → PacketTriple → ℂ,
      (∀ (a b c : ℕ) (z : PacketTriple), ‖w a b c z‖ ≤ 1) →
      (∀ (a b c : ℕ) (z : PacketTriple),
        periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < L →
        w a b c z = 0) →
      (∀ a b c z, w a b c z ≠ 0 → z.1 ∈ U 0 a ∧ z.2.1 ∈ U 1 b ∧ z.2.2 ∈ U 2 c) →
      let G (i : Fin 3) (n : ℕ) := periodicDyadicRestrictCoefficients (U i n) (hU i n) (F i n)
      ‖∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂,
        periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![F 0 a, F 1 b, F 2 c] (w a b c)‖ ≤
        (C / (1 + L) ^ m) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) *
          Real.sqrt (∑ a ∈ S₀, (((2 : ℝ) ^ a) ^ 2 * ‖G 0 a‖) ^ 2) *
          Real.sqrt (∑ b ∈ S₁, (((2 : ℝ) ^ b) ^ 2 * ‖G 1 b‖) ^ 2) *
          Real.sqrt (∑ c ∈ S₂, ‖G 2 c‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := norm_sum_periodicDyadicSelectedConvectionForm_le m
  refine ⟨C, hC, ?_⟩
  intro S₀ S₁ S₂ e F U hU L hL w hw htail hsupport G
  have hterm (a b c : ℕ) :
      periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![G 0 a, G 1 b, G 2 c] (w a b c) =
      periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![F 0 a, F 1 b, F 2 c] (w a b c) := by
    let S : Fin 3 → Set PacketPoint := ![U 0 a, U 1 b, U 2 c]
    have hS (i : Fin 3) : MeasurableSet (S i) := by
      fin_cases i
      · exact hU 0 a
      · exact hU 1 b
      · exact hU 2 c
    have hg : (fun i => periodicDyadicRestrictCoefficients (S i) (hS i)
        (![F 0 a, F 1 b, F 2 c] i)) = ![G 0 a, G 1 b, G 2 c] := by
      funext i
      fin_cases i <;> rfl
    rw [← hg]
    exact periodicDyadicSelectedConvectionForm_restrict _ e _ _ S hS (hsupport a b c)
  simpa only [hterm] using h S₀ S₁ S₂ e G hL w hw htail

set_option maxHeartbeats 800000 in
/-- A signed shell interaction supported in three phase regions is
    bounded by the actual analysis power of the three input signals there.
    The two input slots use weight `R²` and the output uses weight `1`. -/
theorem norm_sum_periodicDyadicSelectedConvectionForm_regional_analysis_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S₀ S₁ S₂ : Finset ℕ) (e : Fin 3 → ComplexVelocity)
      (u : Fin 3 → PeriodicMeanZeroL2) (U : Fin 3 → Set PeriodicFramePhase)
      (_hU : ∀ i, MeasurableSet (U i)) (B : Fin 3 → ℝ),
      (∀ i, 0 ≤ B i) →
      periodicDyadicCoefficientPower 2 (U 0) (periodicDyadicGaussianIsometry (u 0)) ≤ ENNReal.ofReal (B 0 ^ 2) →
      periodicDyadicCoefficientPower 2 (U 1) (periodicDyadicGaussianIsometry (u 1)) ≤ ENNReal.ofReal (B 1 ^ 2) →
      periodicDyadicCoefficientPower 0 (U 2) (periodicDyadicGaussianIsometry (u 2)) ≤ ENNReal.ofReal (B 2 ^ 2) →
      ∀ {L : ℝ}, 0 ≤ L → ∀ w : ℕ → ℕ → ℕ → PacketTriple → ℂ,
      (∀ (a b c : ℕ) (z : PacketTriple), ‖w a b c z‖ ≤ 1) →
      (∀ (a b c : ℕ) (z : PacketTriple),
        periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < L → w a b c z = 0) →
      (∀ a b c z, w a b c z ≠ 0 → ((a : ℤ), z.1) ∈ U 0 ∧ ((b : ℤ), z.2.1) ∈ U 1 ∧ ((c : ℤ), z.2.2) ∈ U 2) →
      let F (i : Fin 3) (k : ℕ) := periodicDyadicUnmaskedShellCoefficients k (u i)
      ‖∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂,
        periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![F 0 a, F 1 b, F 2 c] (w a b c)‖ ≤
        (C / (1 + L) ^ m) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) * B 0 * B 1 * B 2 := by
  obtain ⟨C, hC, h⟩ := norm_sum_periodicDyadicSelectedConvectionForm_restricted_le m
  refine ⟨C, hC, ?_⟩
  intro S₀ S₁ S₂ e u U hU B hB hB₀ hB₁ hB₂ L hL w hw htail hsupport F
  let Uₖ (i : Fin 3) (k : ℕ) : Set PacketPoint := {z | ((k : ℤ), z) ∈ U i}
  have hUₖ (i : Fin 3) (k : ℕ) : MeasurableSet (Uₖ i k) := (hU i).preimage (measurable_const.prodMk measurable_id)
  let G (i : Fin 3) (k : ℕ) := periodicDyadicRestrictCoefficients (Uₖ i k) (hUₖ i k) (F i k)
  have hnorm (i : Fin 3) (S : Finset ℕ) (p : ℕ)
      (hpow : periodicDyadicCoefficientPower p (U i) (periodicDyadicGaussianIsometry (u i)) ≤ ENNReal.ofReal (B i ^ 2)) :
      Real.sqrt (∑ k ∈ S, (((2 : ℝ) ^ k) ^ p * ‖G i k‖) ^ 2) ≤ B i :=
    sqrt_sum_periodicDyadicRegionalShellCoefficient_norm_sq_le p S (U i) (hU i) (u i) (hB i) hpow
  have hbound := h S₀ S₁ S₂ e F Uₖ hUₖ hL w hw htail hsupport
  have h₂ : Real.sqrt (∑ k ∈ S₂, ‖G 2 k‖ ^ 2) ≤ B 2 := by
    simpa only [pow_zero, one_mul] using hnorm 2 S₂ 0 hB₂
  have hfactor : 0 ≤ (C / (1 + L) ^ m) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) := by positivity
  have hfirst := mul_le_mul_of_nonneg_left (hnorm 0 S₀ 2 hB₀) hfactor
  have hsecond := mul_le_mul hfirst (hnorm 1 S₁ 2 hB₁) (Real.sqrt_nonneg _) (mul_nonneg hfactor (hB 0))
  exact hbound.trans (mul_le_mul hsecond h₂ (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hfactor (hB 0)) (hB 1)))

/-- Restricting a signed interaction to a measurable region and its
    complement gives an exact decomposition of the original integral. -/
theorem periodicDyadicSelectedConvectionForm_eq_region_add_compl (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (F : Fin 3 → PeriodicPhaseL2) (w : PacketTriple → ℂ)
    (hw : Measurable w) (hw₁ : ∀ z, ‖w z‖ ≤ 1) (U : Set PacketTriple) (hU : MeasurableSet U) :
    periodicDyadicSelectedConvectionForm k e F w =
      periodicDyadicSelectedConvectionForm k e F (U.indicator w) +
        periodicDyadicSelectedConvectionForm k e F (Uᶜ.indicator w) := by
  let μ := periodicPacketMeasure
  let G (z : PacketTriple) :=
    periodicDyadicConvectionKernel (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2) *
      (centeredPeriodicSynthesisCoefficient (F 0) z.1 * centeredPeriodicSynthesisCoefficient (F 1) z.2.1 *
        (starRingEnd ℂ) (centeredPeriodicSynthesisCoefficient (F 2) z.2.2))
  have hG : Integrable G (μ.prod (μ.prod μ)) :=
    (inner_periodicDyadicShellSolenoidal_convection_eq_integral (k 0) (k 1) (k 2)
      (F 0) (F 1) (F 2) (e 0) (e 1) (e 2)).1
  have hI (V : Set PacketTriple) (hV : MeasurableSet V) :
      Integrable (fun z => V.indicator w z * G z) (μ.prod (μ.prod μ)) := by
    refine hG.bdd_mul (hw.indicator hV).aestronglyMeasurable (c := (1 : ℝ)) ?_
    filter_upwards with z
    classical
    rw [Set.indicator_apply]
    split
    · exact hw₁ z
    · simp
  change (∫ z, w z * G z ∂μ.prod (μ.prod μ)) =
    (∫ z, U.indicator w z * G z ∂μ.prod (μ.prod μ)) + (∫ z, Uᶜ.indicator w z * G z ∂μ.prod (μ.prod μ))
  rw [← integral_add (hI U hU) (hI Uᶜ hU.compl)]
  apply integral_congr_ae
  filter_upwards with z
  classical
  by_cases hz : z ∈ U <;> simp [Set.mem_compl_iff, hz]

set_option maxHeartbeats 800000 in
/-- The phase-tail cutoff provides a measurable region for an exact signed
    decomposition. -/
theorem measurableSet_periodicDyadicConvectionPhaseTail (k : Fin 3 → ℤ) (L : ℝ) :
    MeasurableSet {z : PacketTriple | L ≤ periodicDyadicConvectionPhaseDistance
      (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2} := by
  let p (z : PacketTriple) : Fin 3 → PacketPoint := ![z.1, z.2.1, z.2.2]
  have hp : Measurable p := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  have hD := (measurable_periodicDyadicConvectionPhaseDistance_indexed k).comp hp
  convert measurableSet_le (measurable_const (a := L)) hD using 1

/-- The transition form keeps its sign in the finite shell sum. Subtracting
    it and the remaining on-relation form leaves exactly the off-relation
    contribution, bounded with arbitrary polynomial decay in the threshold. -/
theorem norm_sub_periodicDyadicSelectedConvection_transition_and_near_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S₀ S₁ S₂ : Finset ℕ) (e : Fin 3 → ComplexVelocity)
      (F : Fin 3 → ℕ → PeriodicPhaseL2) {L : ℝ}, 0 ≤ L →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (U : ℕ → ℕ → ℕ → Set PacketTriple),
      (∀ a b c, Measurable (w a b c)) → (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      (∀ a b c, MeasurableSet (U a b c)) →
      let V (a b c : ℕ) := {z : PacketTriple | L ≤ periodicDyadicConvectionPhaseDistance
        (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2}
      let T (g : ℕ → ℕ → ℕ → PacketTriple → ℂ) := ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂,
        periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![F 0 a, F 1 b, F 2 c] (g a b c)
      ‖T w - T (fun a b c => (U a b c).indicator (w a b c)) -
        T (fun a b c => (V a b c)ᶜ.indicator ((U a b c)ᶜ.indicator (w a b c)))‖ ≤
        (C / (1 + L) ^ m) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) *
          Real.sqrt (∑ a ∈ S₀, (((2 : ℝ) ^ a) ^ 2 * ‖F 0 a‖) ^ 2) *
          Real.sqrt (∑ b ∈ S₁, (((2 : ℝ) ^ b) ^ 2 * ‖F 1 b‖) ^ 2) *
          Real.sqrt (∑ c ∈ S₂, ‖F 2 c‖ ^ 2) := by
  classical
  obtain ⟨C, hC, h⟩ := norm_sum_periodicDyadicSelectedConvectionForm_le m
  refine ⟨C, hC, ?_⟩
  intro S₀ S₁ S₂ e F L hL w U hw hw₁ hU V T
  let wTrans (a b c : ℕ) := (U a b c).indicator (w a b c)
  let wOutside (a b c : ℕ) := (U a b c)ᶜ.indicator (w a b c)
  let wNear (a b c : ℕ) := (V a b c)ᶜ.indicator (wOutside a b c)
  let wTail (a b c : ℕ) := (V a b c).indicator (wOutside a b c)
  let Q (a b c : ℕ) := periodicDyadicSelectedConvectionForm
    ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![F 0 a, F 1 b, F 2 c]
  have hOutside (a b c : ℕ) (z : PacketTriple) : ‖wOutside a b c z‖ ≤ 1 := by
    change ‖(U a b c)ᶜ.indicator (w a b c) z‖ ≤ 1
    rw [Set.indicator_apply]
    split
    · exact hw₁ a b c z
    · simp
  have hV (a b c : ℕ) : MeasurableSet (V a b c) :=
    measurableSet_periodicDyadicConvectionPhaseTail ![(a : ℤ), (b : ℤ), (c : ℤ)] L
  have hsplit (a b c : ℕ) : Q a b c (w a b c) =
      Q a b c (wTrans a b c) + Q a b c (wNear a b c) + Q a b c (wTail a b c) := by
    have h₁ : Q a b c (w a b c) = Q a b c (wTrans a b c) + Q a b c (wOutside a b c) :=
      periodicDyadicSelectedConvectionForm_eq_region_add_compl _ _ _ _ (hw a b c) (hw₁ a b c) _ (hU a b c)
    have h₂ : Q a b c (wOutside a b c) = Q a b c (wTail a b c) + Q a b c (wNear a b c) :=
      periodicDyadicSelectedConvectionForm_eq_region_add_compl _ _ _ _
        ((hw a b c).indicator (hU a b c).compl) (hOutside a b c) _ (hV a b c)
    rw [h₁, h₂]
    abel
  have hsum : T w = T wTrans + T wNear + T wTail := by
    change (∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, Q a b c (w a b c)) = _
    simp only [hsplit, Finset.sum_add_distrib]
    rfl
  have htail (a b c : ℕ) (z : PacketTriple) : ‖wTail a b c z‖ ≤ 1 := by
    change ‖(V a b c).indicator (wOutside a b c) z‖ ≤ 1
    rw [Set.indicator_apply]
    split
    · exact hOutside a b c z
    · simp
  have hvanish (a b c : ℕ) (z : PacketTriple)
      (hz : periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < L) :
      wTail a b c z = 0 := by
    have hz' : z ∉ V a b c := not_le_of_gt hz
    exact Set.indicator_of_notMem hz' _
  change ‖T w - T wTrans - T wNear‖ ≤ _
  have heq : T w - T wTrans - T wNear = T wTail := by rw [hsum]; abel
  rw [heq]
  exact h S₀ S₁ S₂ e F hL wTail htail hvanish

set_option maxHeartbeats 1200000 in
/-- Subtract the signed transition form and estimate the remaining
    interaction using the regional norms on the two on-relation pieces
    and the polynomial tail on the off-relation piece. -/
theorem norm_sub_periodicDyadicSelectedConvection_transition_le_of_regions (m : ℕ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (S₀ S₁ S₂ : Finset ℕ) (e : Fin 3 → ComplexVelocity)
      (u : Fin 3 → PeriodicMeanZeroL2) {L : ℝ}, 0 ≤ L →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (U A : ℕ → ℕ → ℕ → Set PacketTriple),
      (∀ a b c, Measurable (w a b c)) → (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      (∀ a b c, MeasurableSet (U a b c)) → (∀ a b c, MeasurableSet (A a b c)) →
      ∀ (R : Bool → Fin 3 → Set PeriodicFramePhase) (_hR : ∀ t i, MeasurableSet (R t i)) (B : Bool → Fin 3 → ℝ),
      (∀ t i, 0 ≤ B t i) →
      (∀ t, periodicDyadicCoefficientPower 2 (R t 0) (periodicDyadicGaussianIsometry (u 0)) ≤ ENNReal.ofReal (B t 0 ^ 2)) →
      (∀ t, periodicDyadicCoefficientPower 2 (R t 1) (periodicDyadicGaussianIsometry (u 1)) ≤ ENNReal.ofReal (B t 1 ^ 2)) →
      (∀ t, periodicDyadicCoefficientPower 0 (R t 2) (periodicDyadicGaussianIsometry (u 2)) ≤ ENNReal.ofReal (B t 2 ^ 2)) →
      (∀ (t : Bool) (a b c : ℕ) (z : PacketTriple), w a b c z ≠ 0 → z ∉ U a b c →
        periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < L →
        z ∈ (if t then A a b c else (A a b c)ᶜ) →
        ((a : ℤ), z.1) ∈ R t 0 ∧ ((b : ℤ), z.2.1) ∈ R t 1 ∧ ((c : ℤ), z.2.2) ∈ R t 2) →
      let F (i : Fin 3) (k : ℕ) := periodicDyadicUnmaskedShellCoefficients k (u i)
      let T (g : ℕ → ℕ → ℕ → PacketTriple → ℂ) := ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂,
        periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![F 0 a, F 1 b, F 2 c] (g a b c)
      ‖T w - T (fun a b c => (U a b c).indicator (w a b c))‖ ≤
        C₀ * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) * (B true 0 * B true 1 * B true 2 + B false 0 * B false 1 * B false 2) +
        (C / (1 + L) ^ m) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) *
          Real.sqrt (∑ a ∈ S₀, (((2 : ℝ) ^ a) ^ 2 * ‖F 0 a‖) ^ 2) *
          Real.sqrt (∑ b ∈ S₁, (((2 : ℝ) ^ b) ^ 2 * ‖F 1 b‖) ^ 2) *
          Real.sqrt (∑ c ∈ S₂, ‖F 2 c‖ ^ 2) := by
  classical
  obtain ⟨C₀, hC₀, hnear⟩ := norm_sum_periodicDyadicSelectedConvectionForm_regional_analysis_le 0
  obtain ⟨C, hC, hfar⟩ := norm_sub_periodicDyadicSelectedConvection_transition_and_near_le m
  refine ⟨C₀, hC₀, C, hC, ?_⟩
  intro S₀ S₁ S₂ e u L hL w U A hw hw₁ hU hA R hR B hB hB₀ hB₁ hB₂ hsupport F T
  let V (a b c : ℕ) := {z : PacketTriple | L ≤ periodicDyadicConvectionPhaseDistance
    (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2}
  let wTrans (a b c : ℕ) := (U a b c).indicator (w a b c)
  let wNear (a b c : ℕ) := (V a b c)ᶜ.indicator ((U a b c)ᶜ.indicator (w a b c))
  let P (t : Bool) (a b c : ℕ) := if t then A a b c else (A a b c)ᶜ
  let G (t : Bool) (a b c : ℕ) := (P t a b c).indicator (wNear a b c)
  have hV (a b c : ℕ) : MeasurableSet (V a b c) :=
    measurableSet_periodicDyadicConvectionPhaseTail ![(a : ℤ), (b : ℤ), (c : ℤ)] L
  have hNm (a b c : ℕ) : Measurable (wNear a b c) := ((hw a b c).indicator (hU a b c).compl).indicator (hV a b c).compl
  have hN₁ (a b c : ℕ) (z : PacketTriple) : ‖wNear a b c z‖ ≤ 1 := by
    change ‖(V a b c)ᶜ.indicator ((U a b c)ᶜ.indicator (w a b c)) z‖ ≤ 1
    by_cases hv : z ∈ (V a b c)ᶜ
    · rw [Set.indicator_of_mem hv]
      by_cases hu : z ∈ (U a b c)ᶜ
      · simpa only [Set.indicator_of_mem hu] using hw₁ a b c z
      · simp only [Set.indicator_of_notMem hu, norm_zero, zero_le_one]
    · simp only [Set.indicator_of_notMem hv, norm_zero, zero_le_one]
  have hG₁ (t : Bool) (a b c : ℕ) (z : PacketTriple) : ‖G t a b c z‖ ≤ 1 := by
    change ‖(P t a b c).indicator (wNear a b c) z‖ ≤ 1
    by_cases hz : z ∈ P t a b c
    · simpa only [Set.indicator_of_mem hz] using hN₁ a b c z
    · simp only [Set.indicator_of_notMem hz, norm_zero, zero_le_one]
  have hGs (t : Bool) (a b c : ℕ) (z : PacketTriple) (hz : G t a b c z ≠ 0) :
      ((a : ℤ), z.1) ∈ R t 0 ∧ ((b : ℤ), z.2.1) ∈ R t 1 ∧ ((c : ℤ), z.2.2) ∈ R t 2 := by
    have hP : z ∈ P t a b c := by
      by_contra hp
      exact hz (Set.indicator_of_notMem hp _)
    have hN : wNear a b c z ≠ 0 := by
      simpa only [G, Set.indicator_of_mem hP] using hz
    have hVz : z ∉ V a b c := fun hv => hN (Set.indicator_of_notMem (fun hn : z ∈ (V a b c)ᶜ => hn hv) _)
    have hU' : (U a b c)ᶜ.indicator (w a b c) z ≠ 0 := by
      have hv : z ∈ (V a b c)ᶜ := hVz
      simpa only [wNear, Set.indicator_of_mem hv] using hN
    have hUz : z ∉ U a b c := fun hu => hU' (Set.indicator_of_notMem (fun hn : z ∈ (U a b c)ᶜ => hn hu) _)
    have hw' : w a b c z ≠ 0 := by
      have hu : z ∈ (U a b c)ᶜ := hUz
      simpa only [Set.indicator_of_mem hu] using hU'
    exact hsupport t a b c z hw' hUz (lt_of_not_ge hVz) hP
  have hsplit (a b c : ℕ) :
      periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![F 0 a, F 1 b, F 2 c] (wNear a b c) =
      periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![F 0 a, F 1 b, F 2 c] (G true a b c) +
      periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![F 0 a, F 1 b, F 2 c] (G false a b c) :=
    periodicDyadicSelectedConvectionForm_eq_region_add_compl _ _ _ _ (hNm a b c) (hN₁ a b c) _ (hA a b c)
  have hsum : T wNear = T (G true) + T (G false) := by
    simp only [T, hsplit, Finset.sum_add_distrib]
  have hpieces (t : Bool) : ‖T (G t)‖ ≤ C₀ * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) * B t 0 * B t 1 * B t 2 := by
    have hz (a b c : ℕ) (z : PacketTriple)
        (hn : periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < 0) : G t a b c z = 0 :=
      False.elim ((not_lt_of_ge (periodicDyadicConvectionPhaseDistance_nonneg ![(a : ℤ), (b : ℤ), (c : ℤ)]
        ![z.1, z.2.1, z.2.2])) hn)
    simpa only [pow_zero, div_one] using hnear S₀ S₁ S₂ e u (R t) (hR t) (B t) (hB t)
      (hB₀ t) (hB₁ t) (hB₂ t) (L := 0) le_rfl (G t) (hG₁ t) hz (hGs t)
  have hnearBound : ‖T wNear‖ ≤ C₀ * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) *
      (B true 0 * B true 1 * B true 2 + B false 0 * B false 1 * B false 2) := by
    rw [hsum]
    exact ((norm_add_le _ _).trans (add_le_add (hpieces true) (hpieces false))).trans_eq (by ring)
  have htailBound := hfar S₀ S₁ S₂ e F hL w U hw hw₁ hU
  change ‖T w - T wTrans‖ ≤ _
  calc
    _ = ‖(T w - T wTrans - T wNear) + T wNear‖ := by rw [sub_add_cancel]
    _ ≤ ‖T w - T wTrans - T wNear‖ + ‖T wNear‖ := norm_add_le _ _
    _ ≤ _ := by rw [add_comm]; exact add_le_add hnearBound htailBound

end NavierStokes
