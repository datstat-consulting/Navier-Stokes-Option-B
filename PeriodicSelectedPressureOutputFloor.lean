import PeriodicAffineSelectedPressureBound
import AnnularRecurrentCore

open MeasureTheory Set

namespace NavierStokes

/-- Both solenoidal factors transfer the wave dot to the opposite input.
    The positive lower frequency is required only on the output. -/
theorem norm_periodicSelectedPressureCoeff_le_of_output_floor
    (D : Finset WaveVector) (a b : WaveVector → ComplexVelocity)
    (hb : ∀ n ∉ D, b n = 0) (haSol : ∀ n, waveDot n (a n) = 0) (hbSol : ∀ n, waveDot n (b n) = 0)
    {q : WaveVector} {L : ℝ} (hL : 0 < L) (hq : L ≤ frequencyMagnitude q) :
    ‖periodicSelectedPressureCoeff D a b q‖ ≤ (9 / L ^ 2) *
      (Real.sqrt (∑ n ∈ D, (frequencyMagnitude n * ‖a n‖) ^ 2) *
        Real.sqrt (∑ n ∈ D, (frequencyMagnitude n * ‖b n‖) ^ 2)) := by
  let X (n : WaveVector) := frequencyMagnitude n * ‖a n‖
  let Y (n : WaveVector) := frequencyMagnitude n * ‖b n‖
  let W := 2 * Real.pi
  have hW : 0 < W := by dsimp only [W]; positivity
  have hYzero (n : WaveVector) (hn : n ∉ D) : Y n ^ 2 = 0 := by simp [Y, hb n hn]
  have hY : Summable (fun n : WaveVector => Y n ^ 2) := summable_of_ne_finset_zero (s := D) hYzero
  let shift : WaveVector ≃ WaveVector := Equiv.subLeft q
  have hShift : (∑ n ∈ D, Y (q - n) ^ 2) ≤ ∑ n ∈ D, Y n ^ 2 := by
    change (∑ n ∈ D, Y (shift n) ^ 2) ≤ _
    have hSum : (∑' n : WaveVector, Y n ^ 2) = ∑ n ∈ D, Y n ^ 2 := tsum_eq_sum hYzero
    have hImage : (∑ n ∈ D.image shift, Y n ^ 2) = (∑ n ∈ D, Y (shift n) ^ 2) :=
      Finset.sum_image shift.injective.injOn
    rw [← hImage, ← hSum]
    exact hY.sum_le_tsum _ fun _ _ => sq_nonneg _
  have hDen : 0 < waveLengthSq q := by
    apply waveLengthSq_pos
    intro h
    rw [h] at hq
    exact (not_le_of_gt hL) (by simpa [frequencyMagnitude, waveLengthSq] using hq)
  have hFrequency : (frequencyMagnitude q) ^ 2 = W ^ 2 * waveLengthSq q := by
    change (W * Real.sqrt (waveLengthSq q)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt hDen.le]
  have hDenLe : L ^ 2 ≤ W ^ 2 * waveLengthSq q := hFrequency ▸ pow_le_pow_left₀ hL.le hq 2
  have hTerm (n : WaveVector) : ‖waveDot q (a n) * waveDot q (b (q - n))‖ ≤
      (9 / W ^ 2) * (X n * Y (q - n)) := by
    have haEq : waveDot q (a n) = waveDot (q - n) (a n) := by
      nth_rw 1 [← sub_add_cancel q n]
      rw [waveDot_add_mode, haSol, add_zero]
    have hbEq : waveDot q (b (q - n)) = waveDot n (b (q - n)) := by
      nth_rw 1 [← sub_add_cancel q n]
      rw [waveDot_add_mode, hbSol, zero_add]
    rw [haEq, hbEq, norm_mul]
    calc
      _ ≤ (3 * Real.sqrt (waveLengthSq (q - n)) * ‖a n‖) *
          (3 * Real.sqrt (waveLengthSq n) * ‖b (q - n)‖) :=
        mul_le_mul (norm_waveDot_le _ _) (norm_waveDot_le _ _) (norm_nonneg _) (by positivity)
      _ = _ := by
        dsimp only [X, Y, frequencyMagnitude]
        change _ = _ * ((W * _) * _ * ((W * _) * _))
        field_simp [hW.ne'] <;> ring
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt D X (fun n => Y (q - n))
  have hCost : (∑ n ∈ D, X n * Y (q - n)) ≤
      Real.sqrt (∑ n ∈ D, X n ^ 2) * Real.sqrt (∑ n ∈ D, Y n ^ 2) :=
    hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hShift) (Real.sqrt_nonneg _))
  let G := Real.sqrt (∑ n ∈ D, X n ^ 2) * Real.sqrt (∑ n ∈ D, Y n ^ 2)
  have hG : 0 ≤ G := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  unfold periodicSelectedPressureCoeff
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hDen.le]
  calc
    _ ≤ ((9 / W ^ 2) * G) / waveLengthSq q := by
      apply div_le_div_of_nonneg_right _ hDen.le
      refine (norm_sum_le _ _).trans ?_
      exact (Finset.sum_le_sum (fun n _ => hTerm n)).trans
        (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hCost (by positivity))
    _ = (9 / (W ^ 2 * waveLengthSq q)) * G := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (pow_pos hL _) hDenLe) hG

#print axioms norm_periodicSelectedPressureCoeff_le_of_output_floor

end NavierStokes
