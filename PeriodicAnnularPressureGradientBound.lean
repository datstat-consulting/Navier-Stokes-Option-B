import PeriodicAffineSelectedPressureBound

open Filter MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 2200000 in
/-- The full pressure coefficient at a nonzero output is paid by the physical
    gradient energy. The frequency floor applies only to the output. -/
theorem norm_fourierPressure_velocityFourierCoeff_le_cellGradient
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (cell : Space)
    {q : WaveVector} {L : ℝ} (hL : 0 < L) (hq : L ≤ frequencyMagnitude q) :
    ‖fourierPressure (velocityFourierCoeff w) q‖ ≤
      (9 / L ^ 2) * cellIntegral cell (gradientSquared w) := by
  let c := velocityFourierCoeff w
  let X (n : WaveVector) := frequencyMagnitude n * ‖c n‖
  let d (n : WaveVector) := waveDot q (c n) * waveDot q (c (q - n))
  let E := cellIntegral cell (gradientSquared w)
  let W := 2 * Real.pi
  have hW : 0 < W := by dsimp only [W]; positivity
  have hE : 0 ≤ E := integral_nonneg (gradientSquared_nonneg w)
  have hDen : 0 < waveLengthSq q := by
    apply waveLengthSq_pos
    intro h
    rw [h] at hq
    exact (not_le_of_gt hL) (by simpa [frequencyMagnitude, waveLengthSq] using hq)
  have hDenLe : L ^ 2 ≤ W ^ 2 * waveLengthSq q := by
    have hFrequency : frequencyMagnitude q ^ 2 = W ^ 2 * waveLengthSq q := by
      change (W * Real.sqrt (waveLengthSq q)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt hDen.le]
    rw [← hFrequency]
    exact pow_le_pow_left₀ hL.le hq 2
  have hTerm (n : WaveVector) : ‖d n‖ ≤ (9 / W ^ 2) * (X n * X (q - n)) := by
    have ha : waveDot q (c n) = waveDot (q - n) (c n) := by
      nth_rw 1 [← sub_add_cancel q n]
      rw [waveDot_add_mode, velocityFourierCoeff_solenoidal hw n, add_zero]
    have hb : waveDot q (c (q - n)) = waveDot n (c (q - n)) := by
      nth_rw 1 [← sub_add_cancel q n]
      rw [waveDot_add_mode, velocityFourierCoeff_solenoidal hw (q - n), zero_add]
    change ‖waveDot q (c n) * waveDot q (c (q - n))‖ ≤ _
    rw [ha, hb, norm_mul]
    calc
      _ ≤ (3 * Real.sqrt (waveLengthSq (q - n)) * ‖c n‖) *
          (3 * Real.sqrt (waveLengthSq n) * ‖c (q - n)‖) :=
        mul_le_mul (norm_waveDot_le _ _) (norm_waveDot_le _ _) (norm_nonneg _) (by positivity)
      _ = _ := by
        dsimp only [X, frequencyMagnitude]
        change _ = _ * ((W * _) * _ * ((W * _) * _))
        field_simp [hW.ne'] <;> ring
  have hFin (S : Finset WaveVector) : (∑ n ∈ S, ‖d n‖) ≤ (9 / W ^ 2) * E := by
    let shift : WaveVector ≃ WaveVector := Equiv.subLeft q
    have hShift : (∑ n ∈ S, X (q - n) ^ 2) ≤ E := by
      change (∑ n ∈ S, X (shift n) ^ 2) ≤ _
      have hImage : (∑ n ∈ S.image shift, X n ^ 2) = ∑ n ∈ S, X (shift n) ^ 2 :=
        Finset.sum_image shift.injective.injOn
      rw [← hImage]
      exact sum_sq_weighted_velocityFourierCoeff_le_cellGradient hw cell (S.image shift)
    have hX : (∑ n ∈ S, X n ^ 2) ≤ E :=
      sum_sq_weighted_velocityFourierCoeff_le_cellGradient hw cell S
    calc
      _ ≤ ∑ n ∈ S, (9 / W ^ 2) * (X n * X (q - n)) := Finset.sum_le_sum fun n _ => hTerm n
      _ = (9 / W ^ 2) * ∑ n ∈ S, X n * X (q - n) := (Finset.mul_sum ..).symm
      _ ≤ (9 / W ^ 2) * E := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Real.sum_mul_le_sqrt_mul_sqrt S X (fun n => X (q - n))).trans ?_
        exact (mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hShift)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by rw [← sq, Real.sq_sqrt hE])
  have hd : Summable (fun n => ‖d n‖) := summable_of_sum_le (fun _ => norm_nonneg _) hFin
  have hc : Summable (fun n => ‖c n‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  have hDot : waveDot q (∑' l, convectionSummand q c c l) = ∑' l, d l := by
    have h := (waveDotCLM q).map_tsum (summable_norm_convectionSummand hc hc q).of_norm
    simpa only [waveDotCLM_apply, convectionSummand, waveDot_smul, d] using h
  have hFreqNe : frequencyUnit ≠ 0 := norm_pos_iff.mp (by rw [norm_frequencyUnit]; positivity)
  have hPressure : fourierPressure c q = -(∑' l, d l) / (waveLengthSq q : ℂ) := by
    rw [fourierPressure, pressureMode, fullConvection, waveDot_smul, hDot]
    field_simp [hFreqNe, Complex.ofReal_ne_zero.mpr hDen.ne']
  change ‖fourierPressure c q‖ ≤ _
  rw [hPressure, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hDen.le]
  calc
    _ ≤ ((9 / W ^ 2) * E) / waveLengthSq q :=
      div_le_div_of_nonneg_right ((norm_tsum_le_tsum_norm hd).trans (hd.tsum_le_of_sum_le hFin)) hDen.le
    _ = (9 / (W ^ 2 * waveLengthSq q)) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos hL 2) hDenLe) hE

#print axioms norm_fourierPressure_velocityFourierCoeff_le_cellGradient

end NavierStokes
