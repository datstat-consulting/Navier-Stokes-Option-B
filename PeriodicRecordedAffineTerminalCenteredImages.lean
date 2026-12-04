import PeriodicRecordedAffineTerminalWeightedComparison
import FourierMoments

open MeasureTheory Set

namespace NavierStokes

/-- Integer translation of the physical unit cell. -/
def periodicCellIntegerShift (n : WaveVector) : Space := fun i => (n i : ℝ)

@[simp] theorem periodicCellIntegerShift_zero : periodicCellIntegerShift 0 = 0 := by
  funext i
  simp [periodicCellIntegerShift]

theorem periodicCellIntegerShift_add (n m : WaveVector) :
    periodicCellIntegerShift (n + m) = periodicCellIntegerShift n + periodicCellIntegerShift m := by
  funext i
  simp [periodicCellIntegerShift]

theorem periodicCellIntegerShift_single (i : Fin 3) : periodicCellIntegerShift (Pi.single i (1 : ℤ)) = basis i := by
  funext j
  by_cases h : j = i <;> simp [periodicCellIntegerShift, basis, Pi.single_apply, h]

private theorem one_le_norm_periodicCellIntegerShift {n : WaveVector} (hn : n ≠ 0) :
    1 ≤ ‖periodicCellIntegerShift n‖ := by
  by_contra! hl
  apply hn
  funext i
  have hi : |(n i : ℝ)| < 1 := (norm_le_pi_norm (periodicCellIntegerShift n) i).trans_lt hl
  have hi' : |n i| < (1 : ℤ) := by exact_mod_cast hi
  have := abs_lt.mp hi'
  simp only [Pi.zero_apply]
  omega

private theorem one_add_waveSize_le_centered_image {n : WaveVector} (hn : n ≠ 0)
    {x center : Space} (hx : ‖x - center‖ ≤ 1 / 2) :
    1 + waveSize n ≤ 8 * ‖x + periodicCellIntegerShift n - center‖ := by
  have hN := one_le_norm_periodicCellIntegerShift hn
  have hsize : waveSize n ≤ 3 * ‖periodicCellIntegerShift n‖ := by
    calc
      _ ≤ ∑ _i : Fin 3, ‖periodicCellIntegerShift n‖ :=
        Finset.sum_le_sum fun i _ => norm_le_pi_norm (periodicCellIntegerShift n) i
      _ = _ := by simp [nsmul_eq_mul]
  have hdist : ‖periodicCellIntegerShift n‖ ≤ ‖x + periodicCellIntegerShift n - center‖ + ‖x - center‖ := by
    have he : (x + periodicCellIntegerShift n - center) - (x - center) = periodicCellIntegerShift n := by abel
    simpa only [he] using norm_sub_le (x + periodicCellIntegerShift n - center) (x - center)
  linarith only [hN, hsize, hdist, hx]

/-- The affine image of a nonzero period translate lies at least one
    scale times its lattice distance from the center, uniformly over
    the centered physical cell. -/
theorem normalized_centeredCell_image_distance_le {scale E : ℝ} (hscale : 0 < scale) (hE : 0 < E)
    (F : Space ≃L[ℝ] Space) (hF : ‖F.toContinuousLinearMap‖ ≤ E)
    {x center : Space} (hx : ‖x - center‖ ≤ 1 / 2) {n : WaveVector} (hn : n ≠ 0) :
    (scale / (8 * E)) * (1 + waveSize n) ≤ ‖scale • F.symm (x + periodicCellIntegerShift n - center)‖ := by
  let v := x + periodicCellIntegerShift n - center
  have hbound : ‖v‖ ≤ E * ‖F.symm v‖ := calc
    _ = ‖F.toContinuousLinearMap (F.symm v)‖ := by rw [ContinuousLinearEquiv.coe_coe, F.apply_symm_apply]
    _ ≤ _ := (F.toContinuousLinearMap.le_opNorm (F.symm v)).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
  have h := (one_add_waveSize_le_centered_image hn hx).trans (mul_le_mul_of_nonneg_left hbound (by norm_num))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
  rw [show scale / (8 * E) * (1 + waveSize n) = scale * ((1 + waveSize n) / (8 * E)) by ring]
  apply mul_le_mul_of_nonneg_left _ hscale.le
  exact (div_le_iff₀ (by positivity : 0 < 8 * E)).mpr (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h)

set_option maxHeartbeats 4400000 in
/-- On the centered physical cell the other copies of a Schwartz packet
    contribute at most order scale to the power minus six before the
    physical amplitude factor. The same exact periodization is absolutely
    summable there. -/
theorem exists_norm_periodicChartImageTail_le :
    ∃ K ≥ (0 : ℝ), ∀ {scale E C : ℝ}, 0 < scale → 0 < E → 0 ≤ C →
      ∀ (F : Space ≃L[ℝ] Space), ‖F.toContinuousLinearMap‖ ≤ E → ∀ (ψ : Space → Space),
      (∀ y, ‖ψ y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ)) →
      ∀ {x center : Space}, ‖x - center‖ ≤ 1 / 2 →
      let image (n : WaveVector) := ψ (scale • F.symm (x + periodicCellIntegerShift n - center))
      Summable (fun n => ‖image n‖) ∧
      ‖(∑' n, image n) - ψ (scale • F.symm (x - center))‖ ≤
        K * (C * (8 * E) ^ (6 : ℕ) / scale ^ (6 : ℕ)) := by
  classical
  let w (n : WaveVector) := (waveWeight 6 n)⁻¹
  have hw : Summable w := summable_inv_waveWeight_six
  have hw₀ (n : WaveVector) : 0 ≤ w n := inv_nonneg.mpr (waveWeight_nonneg 6 n)
  refine ⟨∑' n, w n, tsum_nonneg hw₀, ?_⟩
  intro scale E C hscale hE hC F hF ψ hψ x center hx image
  let B := C * (8 * E) ^ (6 : ℕ) / scale ^ (6 : ℕ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let tail (n : WaveVector) := if n = 0 then (0 : Space) else image n
  have hBound (n : WaveVector) : ‖tail n‖ ≤ B * w n := by
    by_cases hn : n = 0
    · simpa only [tail, if_pos hn, norm_zero] using mul_nonneg hB (hw₀ n)
    have hdist := normalized_centeredCell_image_distance_le hscale hE F hF hx hn
    have hWeight : 0 < (scale / (8 * E)) * (1 + waveSize n) := by positivity [waveSize_nonneg n]
    have hNorm : (scale / (8 * E)) * (1 + waveSize n) ≤
        1 + ‖scale • F.symm (x + periodicCellIntegerShift n - center)‖ := by linarith only [hdist]
    simp only [tail, if_neg hn]
    calc
      _ ≤ C / (1 + ‖scale • F.symm (x + periodicCellIntegerShift n - center)‖) ^ (6 : ℕ) := hψ _
      _ ≤ C / ((scale / (8 * E)) * (1 + waveSize n)) ^ (6 : ℕ) :=
        div_le_div_of_nonneg_left hC (pow_pos hWeight _) (pow_le_pow_left₀ hWeight.le hNorm _)
      _ = _ := by
        change _ = B * ((1 + waveSize n) ^ (6 : ℕ))⁻¹
        rw [mul_pow, div_pow]
        dsimp only [B]
        field_simp [hscale.ne', hE.ne', ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (waveSize_nonneg n))]
  have hTailNorm : Summable (fun n => ‖tail n‖) := (hw.mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _) hBound
  have hNormPart : Summable (fun n : WaveVector => if n = 0 then ‖image 0‖ else (0 : ℝ)) :=
    (hasSum_single 0 (by intro n hn; simp [hn])).summable
  have hSumNorm : Summable (fun n => ‖image n‖) := (hNormPart.add hTailNorm).congr (fun n => by
    by_cases hn : n = 0 <;> simp [tail, hn])
  have hPart : Summable (fun n : WaveVector => if n = 0 then image 0 else (0 : Space)) :=
    (hasSum_single 0 (by intro n hn; simp [hn])).summable
  have hTail : Summable tail := hTailNorm.of_norm
  have hSum : (∑' n, image n) = image 0 + ∑' n, tail n := by
    rw [← tsum_ite_eq (0 : WaveVector) (fun _ => image 0), ← hPart.tsum_add hTail]
    exact tsum_congr fun n => by by_cases hn : n = 0 <;> simp [tail, hn]
  refine ⟨hSumNorm, ?_⟩
  rw [hSum, show image 0 = ψ (scale • F.symm (x - center)) by simp [image],
    add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hTailNorm).trans ((hTailNorm.tsum_le_tsum hBound (hw.mul_left B)).trans_eq
    (by rw [hw.tsum_mul_left, mul_comm]))

#print axioms normalized_centeredCell_image_distance_le
#print axioms exists_norm_periodicChartImageTail_le

end NavierStokes
