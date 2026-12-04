import OwnershipVelocityParent
import PeriodicConvectionTail
import PeriodicCoreDetector
import PeriodicLerayRetention

/-!
# Derivative bound for localized velocity

The square partition controls the overlap in shell synthesis. On each
active shell the physical gradient costs at most four times its dyadic
scale, so the constant does not grow with the number of shells.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 850000 in
theorem sum_periodicDyadicShellSynthesis_gradient_le (K : Finset ℤ) (E : Finset WaveVector)
    (F : ℤ → PeriodicPhaseL2) :
    ∑ n ∈ E, (frequencyMagnitude n * ‖periodicModeFunctional n (∑ k ∈ K, periodicDyadicShellSynthesis k (F k))‖) ^ 2 ≤
      16 * ∑ k ∈ K, (periodicDyadicScale k * ‖F k‖) ^ 2 := by
  let V (k : ℤ) := periodicPacketIsometry (periodicGaussianWindow (periodicDyadicScale k))
    (lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
  let U (k : ℤ) := (V k).toContinuousLinearMap.adjoint (F k)
  let p := periodicDyadicBand
  have hU (k : ℤ) : ‖U k‖ ≤ ‖F k‖ := by
    refine ((V k).toContinuousLinearMap.adjoint.le_opNorm (F k)).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) (V k).norm_toContinuousLinearMap_le
  have hcoef (k : ℤ) (n : WaveVector) :
      periodicModeFunctional n (periodicDyadicShellSynthesis k (F k)) =
        (p k n : ℂ) * periodicModeFunctional n (U k) := by
    simp only [periodicModeFunctional_apply, periodicDyadicShellSynthesis, ContinuousLinearMap.comp_apply,
      periodicFourierBandCLM_apply, mFourierCoeff_periodicFourierBand]
    by_cases hn : n ∈ periodicDyadicBandModes k
    · rw [if_pos hn]
    · simp only [if_neg hn, p, periodicDyadicBand_eq_zero_of_notMem hn, Complex.ofReal_zero, zero_mul]
  have hp (n : WaveVector) : ∑ k ∈ K, (p k n) ^ 2 ≤ 1 := by
    by_cases hn : n = 0
    · subst n
      have hz (k : ℤ) : p k 0 = 0 := periodicDyadicBand_eq_zero_of_notMem (periodicDyadicBandModes_zero_notMem k)
      simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_le_one]
    · have hs : (∑' k : ℤ, ENNReal.ofReal (p k n ^ 2)) = 1 := by
        simpa only [p, periodicBandWeight_periodicDyadicBand_eq] using tsum_periodicDyadicBandWeight_eq_one hn
      apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg (p k n)), ENNReal.ofReal_one, ← hs]
      exact ENNReal.sum_le_tsum _
  have hmode (n : WaveVector) :
      (frequencyMagnitude n * ‖periodicModeFunctional n (∑ k ∈ K, periodicDyadicShellSynthesis k (F k))‖) ^ 2 ≤
        16 * ∑ k ∈ K, (periodicDyadicScale k * ‖periodicModeFunctional n (U k)‖) ^ 2 := by
    let y (k : ℤ) := periodicDyadicScale k * ‖periodicModeFunctional n (U k)‖
    have hsum : ∑ k ∈ K, |p k n| * y k ≤ Real.sqrt (∑ k ∈ K, y k ^ 2) := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt K (fun k => |p k n|) y).trans ?_
      simp only [sq_abs]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt (hp n)).trans_eq Real.sqrt_one)
    have hle : frequencyMagnitude n * ‖periodicModeFunctional n (∑ k ∈ K, periodicDyadicShellSynthesis k (F k))‖ ≤
        4 * Real.sqrt (∑ k ∈ K, y k ^ 2) := by
      rw [map_sum]
      calc
        _ ≤ ∑ k ∈ K, frequencyMagnitude n * ‖periodicModeFunctional n (periodicDyadicShellSynthesis k (F k))‖ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (frequencyMagnitude_nonneg n)
        _ ≤ ∑ k ∈ K, 4 * (|p k n| * y k) := by
          apply Finset.sum_le_sum
          intro k _
          rw [hcoef, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          by_cases hn : n ∈ periodicDyadicBandModes k
          · refine (mul_le_mul_of_nonneg_right (mem_periodicDyadicBandModes.mp hn).2.le (by positivity)).trans_eq ?_
            dsimp only [y]
            ring
          · simp only [p, periodicDyadicBand_eq_zero_of_notMem hn, abs_zero, zero_mul, mul_zero, le_rfl]
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    refine (pow_le_pow_left₀ (mul_nonneg (frequencyMagnitude_nonneg n) (norm_nonneg _)) hle 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    norm_num [y]
  calc
    _ ≤ ∑ n ∈ E, 16 * ∑ k ∈ K, (periodicDyadicScale k * ‖periodicModeFunctional n (U k)‖) ^ 2 :=
      Finset.sum_le_sum fun n _ => hmode n
    _ = 16 * ∑ k ∈ K, periodicDyadicScale k ^ 2 * ∑ n ∈ E, ‖periodicModeFunctional n (U k)‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [mul_pow, Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro k _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ((sum_norm_sq_periodicModeFunctional_le E (U k)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hU k) 2)) (sq_nonneg _)

set_option maxHeartbeats 620000 in
/-- The projected velocity inherits the weighted bound from its masked
    shell coefficients, with the same constant for every Fourier section. -/
theorem sum_periodicLerayLocalizedModes_gradient_le_masked (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketTorus × WaveVector, a (k, z) = 0) (d : WaveVector → ComplexVelocity) :
    let f := periodicSolenoidalSectionSignal E hE₀ d
    let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
    ∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m n i‖) ^ 2 ≤
      16 * ∑ i : Fin 3, ∑ k ∈ K, (periodicDyadicScale k * ‖periodicDyadicMaskedShellCoefficients a ha ha₁ k (f i)‖) ^ 2 := by
  intro f m
  let Q := periodicDyadicAmbientAntiWick a ha ha₁
  let q (n : WaveVector) (i : Fin 3) := periodicModeFunctional n (Q (f i))
  have hm (n : WaveVector) (hn : n ∈ E) : m n = lerayMode n (q n) := by
    rw [show m = periodicDyadicLerayLocalizedModes E a ha ha₁ d from rfl,
      periodicDyadicLerayLocalizedModes, if_pos hn]
    rfl
  calc
    _ ≤ ∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖q n i‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      simp only [hm n hn, mul_pow, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_sq_norm_lerayMode_le n (q n)) (sq_nonneg _)
    _ = ∑ i : Fin 3, ∑ n ∈ E, (frequencyMagnitude n * ‖q n i‖) ^ 2 := Finset.sum_comm
    _ ≤ ∑ i : Fin 3, 16 * ∑ k ∈ K,
        (periodicDyadicScale k * ‖periodicDyadicMaskedShellCoefficients a ha ha₁ k (f i)‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simp only [q, Q, periodicDyadicAmbientAntiWick_eq_sum_shellSynthesis K a ha ha₁ haK]
      exact sum_periodicDyadicShellSynthesis_gradient_le K E _
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem ofReal_norm_sq_periodicMaskedShell_le (a : PeriodicFramePhase → ℝ)
    (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (ha₀ : ∀ z, 0 ≤ a z) (k : ℤ) (f : PeriodicSignalL2) :
    ENNReal.ofReal (‖periodicDyadicMaskedShellCoefficients a ha ha₁ k f‖ ^ 2) ≤
      periodicDyadicWeightedShellPower (fun z => ENNReal.ofReal (Real.sqrt (a (k, z)))) k f := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← lintegral_sq_periodicPhaseL2,
    periodicDyadicWeightedShellPower_sqrt_eq (fun z => a (k, z)) (fun z => ha₀ (k, z))]
  apply lintegral_mono_ae
  filter_upwards [coeFn_periodicDyadicMaskedShellCoefficients a ha ha₁ k f] with z hz
  rw [hz, enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha₀ (k, z)),
    ← ENNReal.ofReal_pow (ha₀ (k, z))]
  have h : a (k, z) ^ 2 ≤ a (k, z) := by
    rw [sq]
    exact mul_le_of_le_one_right (ha₀ (k, z)) ((le_abs_self _).trans (ha₁ (k, z)))
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl

set_option maxHeartbeats 770000 in
/-- The output derivative in the localized transport estimate is
    controlled by the masked diffusion form and its off-collar remainder. -/
theorem exists_periodicLerayLocalizedModes_gradient_le_masked_diffusion :
    ∃ A ≥ (0 : ℝ), ∀ order : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 0 < L →
      ∀ (B : ℝ) (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
      (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1), (∀ z, 0 ≤ a z) →
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      (∀ k ∉ K, ∀ z : PacketTorus × WaveVector, a (k, z) = 0) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        Real.sqrt (a (k, z)) ≤ B * Real.sqrt (a (k, w))) →
      ∀ d : WaveVector → ComplexVelocity,
      let f := periodicSolenoidalSectionSignal E hE₀ d
      let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let df (i j : Fin 3) := periodicSpectralDerivative E j (f i)
      ENNReal.ofReal (∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m n i‖) ^ 2) ≤
        576 * ∑ i : Fin 3, ((ENNReal.ofReal B * ENNReal.ofReal A) ^ 2 *
          (∑ j : Fin 3, ENNReal.ofReal (⟪Q (df i j), df i j⟫_ℂ).re) +
          ENNReal.ofReal (C / L ^ order) ^ 2 *
            (∑ j : Fin 3, ∫⁻ y : PacketTorus, ‖df i j y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure)) := by
  obtain ⟨A, hA, h⟩ := periodic_weighted_annular_ellipticity_antiWick
  refine ⟨A, hA, fun order => ?_⟩
  obtain ⟨C, hC, h⟩ := h order
  refine ⟨C, hC, ?_⟩
  intro L hL B K E hE₀ a ha ha₁ ha₀ hE haK hnear d f m Q df
  let X (i : Fin 3) := (ENNReal.ofReal B * ENNReal.ofReal A) ^ 2 *
    (∑ j : Fin 3, ENNReal.ofReal (⟪Q (df i j), df i j⟫_ℂ).re) +
    ENNReal.ofReal (C / L ^ order) ^ 2 *
      (∑ j : Fin 3, ∫⁻ y : PacketTorus, ‖df i j y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure)
  have hs := ENNReal.ofReal_le_ofReal (sum_periodicLerayLocalizedModes_gradient_le_masked K E hE₀ a ha ha₁ haK d)
  simp only [ENNReal.ofReal_mul (by norm_num : 0 ≤ (16 : ℝ)), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at hs ⊢
  refine hs.trans ?_
  calc
    _ ≤ 16 * ∑ i : Fin 3, (36 * X i) := by
      apply mul_le_mul_right _ _
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.sum_le_sum fun k _ => ?_).trans (h hL B K E a ha ha₁ ha₀ hE haK hnear (f i))
      rw [ENNReal.ofReal_pow (mul_nonneg (periodicDyadicScale_pos k).le (norm_nonneg _)),
        ENNReal.ofReal_mul (periodicDyadicScale_pos k).le, mul_pow,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact mul_le_mul_right (ofReal_norm_sq_periodicMaskedShell_le a ha ha₁ ha₀ k (f i)) _
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]; norm_num [X]

end NavierStokes
