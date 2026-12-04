import PeriodicAffineSelectedPressureBound
import FourierLattice

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private theorem norm_periodicSelectedPressureCoeff_le_pair_sum
    (N K : Finset WaveVector) (a b : WaveVector → ComplexVelocity)
    (hb : ∀ n ∉ K, b n = 0) (q : WaveVector) :
    ‖periodicSelectedPressureCoeff N a b q‖ ≤
      9 * ∑ n ∈ N.filter (fun n => q - n ∈ K), ‖a n‖ * ‖b (q - n)‖ := by
  by_cases hq : q = 0
  · subst q
    simp only [periodicSelectedPressureCoeff, waveDot_zero_mode, mul_zero, Finset.sum_const_zero,
      neg_zero, zero_div, norm_zero]
    positivity
  let P := N.filter (fun n => q - n ∈ K)
  let V (n : WaveVector) := waveDot q (a n) * waveDot q (b (q - n))
  have hL : 0 < waveLengthSq q := waveLengthSq_pos hq
  have hSum : (∑ n ∈ P, V n) = ∑ n ∈ N, V n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnP
    have ho : q - n ∉ K := fun h => hnP (Finset.mem_filter.mpr ⟨hn, h⟩)
    simp [V, hb _ ho, waveDot]
  have hTerm (n : WaveVector) : ‖V n‖ ≤
      (9 * waveLengthSq q) * (‖a n‖ * ‖b (q - n)‖) := by
    change ‖waveDot q (a n) * waveDot q (b (q - n))‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (3 * Real.sqrt (waveLengthSq q) * ‖a n‖) *
          (3 * Real.sqrt (waveLengthSq q) * ‖b (q - n)‖) :=
        mul_le_mul (norm_waveDot_le q (a n)) (norm_waveDot_le q (b (q - n)))
          (norm_nonneg _) (by positivity)
      _ = _ := by
        conv_rhs => rw [← Real.sq_sqrt hL.le]
        ring
  change ‖-(∑ n ∈ N, V n) / (waveLengthSq q : ℂ)‖ ≤ 9 * ∑ n ∈ P, ‖a n‖ * ‖b (q - n)‖
  rw [← hSum, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hL.le]
  apply (div_le_iff₀ hL).mpr
  calc
    _ ≤ ∑ n ∈ P, (9 * waveLengthSq q) * (‖a n‖ * ‖b (q - n)‖) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hTerm n)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Cauchy-Schwarz with the inverse-frequency convolution controls the
    pressure square sum using the two actual input gradient energies. -/
theorem sqrt_sum_sq_norm_periodicSelectedPressureCoeff_le_convolution
    {M : ℝ} (hM : 1 ≤ M) (E N K : Finset WaveVector) (a b : WaveVector → ComplexVelocity)
    (hb : ∀ n ∉ K, b n = 0)
    (hN : ∀ n ∈ N, M ≤ frequencyMagnitude n) (hK : ∀ n ∈ K, M ≤ frequencyMagnitude n) :
    Real.sqrt (∑ q ∈ E, ‖periodicSelectedPressureCoeff N a b q‖ ^ 2) ≤
      (9 * Real.sqrt (20 / M)) *
        (Real.sqrt (∑ n ∈ N, (frequencyMagnitude n * ‖a n‖) ^ 2) *
          Real.sqrt (∑ n ∈ K, (frequencyMagnitude n * ‖b n‖) ^ 2)) := by
  classical
  let A (n : WaveVector) := frequencyMagnitude n * ‖a n‖
  let B (n : WaveVector) := frequencyMagnitude n * ‖b n‖
  let P (q : WaveVector) := N.filter fun n => q - n ∈ K
  let Z (q : WaveVector) := ∑ n ∈ P q, A n ^ 2 * B (q - n) ^ 2
  let C := 9 * Real.sqrt (20 / M)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hZ (q : WaveVector) : 0 ≤ Z q :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hSlice (q : WaveVector) : ‖periodicSelectedPressureCoeff N a b q‖ ≤ C * Real.sqrt (Z q) := by
    let W (n : WaveVector) := (frequencyMagnitude n)⁻¹ * (frequencyMagnitude (q - n))⁻¹
    have hW : (∑ n ∈ P q, W n ^ 2) ≤ 20 / M := by
      simp only [W, mul_pow, inv_pow]
      exact sum_inv_frequency_sq_convolution_le_of_large_input (P q) q hM (fun n hn =>
        (hN n (Finset.mem_filter.mp hn).1).trans (le_max_left _ _))
    have hCancel (n : WaveVector) (hn : n ∈ P q) :
        ‖a n‖ * ‖b (q - n)‖ = W n * (A n * B (q - n)) := by
      have h₁ : 0 < frequencyMagnitude n := zero_lt_one.trans_le (hM.trans (hN n (Finset.mem_filter.mp hn).1))
      have h₂ : 0 < frequencyMagnitude (q - n) :=
        zero_lt_one.trans_le (hM.trans (hK _ (Finset.mem_filter.mp hn).2))
      dsimp only [W, A, B]
      field_simp [h₁.ne', h₂.ne'] <;> ring
    have hSchwarz := Real.sum_mul_le_sqrt_mul_sqrt (P q) W (fun n => A n * B (q - n))
    simp only [mul_pow] at hSchwarz
    have hEZ : (∑ n ∈ P q, ‖a n‖ * ‖b (q - n)‖) = ∑ n ∈ P q, W n * (A n * B (q - n)) :=
      Finset.sum_congr rfl hCancel
    have hPressure := norm_periodicSelectedPressureCoeff_le_pair_sum N K a b hb q
    change ‖periodicSelectedPressureCoeff N a b q‖ ≤ 9 * ∑ n ∈ P q, ‖a n‖ * ‖b (q - n)‖ at hPressure
    rw [hEZ] at hPressure
    exact hPressure.trans ((mul_le_mul_of_nonneg_left
      (hSchwarz.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hW) (Real.sqrt_nonneg _)))
      (by norm_num)).trans_eq (by dsimp only [C, Z]; ring))
  have hOutside (n : WaveVector) (hn : n ∉ K) : B n ^ 2 = 0 := by
    simp [B, hb n hn]
  have hSummable : Summable (fun n => B n ^ 2) := summable_of_ne_finset_zero (s := K) hOutside
  have hShift (n : WaveVector) : (∑ q ∈ E, B (q - n) ^ 2) ≤ ∑ x ∈ K, B x ^ 2 := by
    have hshift := (Equiv.subRight n).summable_iff.mpr hSummable
    exact (hshift.sum_le_tsum E (fun _ _ => sq_nonneg _)).trans_eq
      (((Equiv.subRight n).tsum_eq (fun x => B x ^ 2)).trans (tsum_eq_sum hOutside))
  have hTotal : (∑ q ∈ E, Z q) ≤ (∑ n ∈ N, A n ^ 2) * (∑ n ∈ K, B n ^ 2) := by
    calc
      _ ≤ ∑ q ∈ E, ∑ n ∈ N, A n ^ 2 * B (q - n) ^ 2 := Finset.sum_le_sum fun q _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
          mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ∑ n ∈ N, A n ^ 2 * ∑ q ∈ E, B (q - n) ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hShift n) (sq_nonneg _)
  have hSquares (q : WaveVector) : ‖periodicSelectedPressureCoeff N a b q‖ ^ 2 ≤ C ^ 2 * Z q := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hSlice q) 2
    rwa [mul_pow, Real.sq_sqrt (hZ q)] at h
  calc
    _ ≤ Real.sqrt (∑ q ∈ E, C ^ 2 * Z q) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun q _ => hSquares q)
    _ ≤ Real.sqrt (C ^ 2 * ((∑ n ∈ N, A n ^ 2) * (∑ n ∈ K, B n ^ 2))) := by
      rw [← Finset.mul_sum]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hTotal (sq_nonneg _))
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- The output derivative test pairs with the sharper pressure square
    sum on the same physical cell. -/
theorem norm_affineSelectedPressurePairing_cutoffDerivative_le_convolution
    {scale M : ℝ} (hscale : 0 < scale) (hM : 1 ≤ M) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hsupport : tsupport χ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    {Ψ : Space → Space} (hΨ : Continuous Ψ)
    (E N K : Finset WaveVector) (a b : WaveVector → ComplexVelocity)
    (hb : ∀ n ∉ K, b n = 0)
    (hN : ∀ n ∈ N, M ≤ frequencyMagnitude n) (hK : ∀ n ∈ K, M ≤ frequencyMagnitude n) :
    ‖(↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ E, periodicSelectedPressureCoeff N a b q *
        affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
          (fun y => (fderiv ℝ χ y (Ψ y) : ℂ)) q)‖ ≤
      (scale⁻¹ * Real.sqrt scale) * (9 * Real.sqrt (20 / M)) *
        (Real.sqrt (∑ n ∈ N, (frequencyMagnitude n * ‖a n‖) ^ 2) *
          Real.sqrt (∑ n ∈ K, (frequencyMagnitude n * ‖b n‖) ^ 2)) *
        Real.sqrt (∫ y, |fderiv ℝ χ y (Ψ y)| ^ 2) := by
  let F (y : Space) : ℂ := fderiv ℝ χ y (Ψ y)
  have hF : Continuous F :=
    Complex.continuous_ofReal.comp ((hχ.continuous_fderiv one_ne_zero).clm_apply hΨ)
  have hFsupport : tsupport F ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro y hy
    by_contra hnot
    have hz : fderiv ℝ χ y = 0 := fderiv_of_notMem_tsupport ℝ hnot
    exact hy (by simp [F, hz])
  have hpressure := norm_affineSelectedPressurePairing_le hscale e hdet center corner
    hF (hFsupport.trans hsupport) E N a b
  have hFNorm (y : Space) : ‖F y‖ = |fderiv ℝ χ y (Ψ y)| := by
    simp only [F, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hFNorm] at hpressure
  exact hpressure.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_sum_sq_norm_periodicSelectedPressureCoeff_le_convolution hM E N K a b hb hN hK)
      (mul_nonneg (inv_nonneg.mpr hscale.le) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)).trans_eq (by ring))

end NavierStokes
