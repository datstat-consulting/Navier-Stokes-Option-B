import PeriodicAffineInverseFrequencySampling
import PeriodicAffineWeightedFourierSampling

open MeasureTheory Set

namespace NavierStokes

private theorem affineWeightedDouble_sq_sum_le (u : Fin 3 → ℝ) :
    (∑ i : Fin 3, u i) ^ 2 ≤ 3 * ∑ i : Fin 3, u i ^ 2 := by
  simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) u (fun _ => (1 : ℝ))

set_option maxHeartbeats 8000000 in
/-- A common spatial majorant controls a weighted sum of nine affine
    Fourier profiles whenever the scalar sampling estimate is available. -/
theorem sum_affineDoubleProfile_le_weighted_majorant
    (B : Space →L[ℝ] Space) (center : Space) (F : Fin 3 → Fin 3 → Space → ℂ) (g : Space → ℝ)
    (w : WaveVector → ℝ) (A : ℝ) (K : Finset WaveVector)
    (hF : ∀ j i, Continuous (F j i)) (hFc : ∀ j i, HasCompactSupport (F j i))
    (hg : Continuous g) (hgc : HasCompactSupport g) (hw : ∀ k ∈ K, 0 ≤ w k) (hA : 0 ≤ A)
    (hpoint : ∀ j i y, ‖F j i y‖ ≤ g y)
    (hsample : ∀ j i, (∑ k ∈ K, ‖affineScalarFourierTest B center (F j i) k‖ ^ 2 * w k) ≤
      A * (2 * (∫ y, ‖F j i y‖) ^ 2 + ∫ y, ‖F j i y‖ ^ 2)) :
    (∑ k ∈ K, (∑ j : Fin 3, ∑ i : Fin 3, ‖affineScalarFourierTest B center (F j i) k‖) ^ 2 * w k) ≤
      81 * A * (2 * (∫ y, g y) ^ 2 + ∫ y, g y ^ 2) := by
  let v (k : WaveVector) (j i : Fin 3) := ‖affineScalarFourierTest B center (F j i) k‖
  have hpointSum (k : WaveVector) : (∑ j : Fin 3, ∑ i : Fin 3, v k j i) ^ 2 ≤
      9 * ∑ j : Fin 3, ∑ i : Fin 3, v k j i ^ 2 := by
    calc
      _ ≤ 3 * ∑ j : Fin 3, (∑ i : Fin 3, v k j i) ^ 2 := affineWeightedDouble_sq_sum_le _
      _ ≤ 3 * ∑ j : Fin 3, (3 * ∑ i : Fin 3, v k j i ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => affineWeightedDouble_sq_sum_le _) (by norm_num)
      _ = 3 * (3 * ∑ j : Fin 3, ∑ i : Fin 3, v k j i ^ 2) := by rw [← Finset.mul_sum]
      _ = _ := by ring
  have hgInt : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hgSqInt : Integrable (fun y => g y ^ 2) := by
    apply (hg.pow 2).integrable_of_hasCompactSupport
    apply hgc.mono'
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hFInt (j i : Fin 3) : Integrable (fun y => ‖F j i y‖) :=
    ((hF j i).integrable_of_hasCompactSupport (hFc j i)).norm
  have hFSqInt (j i : Fin 3) : Integrable (fun y => ‖F j i y‖ ^ 2) := by
    apply ((hF j i).norm.pow 2).integrable_of_hasCompactSupport
    apply (hFc j i).mono'
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hint₁ (j i : Fin 3) : (∫ y, ‖F j i y‖) ≤ ∫ y, g y :=
    integral_mono (hFInt j i) hgInt (hpoint j i)
  have hint₂ (j i : Fin 3) : (∫ y, ‖F j i y‖ ^ 2) ≤ ∫ y, g y ^ 2 := by
    apply integral_mono (hFSqInt j i) hgSqInt
    intro y
    exact pow_le_pow_left₀ (norm_nonneg _) (hpoint j i y) 2
  have hs (j i : Fin 3) : (∑ k ∈ K, v k j i ^ 2 * w k) ≤
      A * (2 * (∫ y, g y) ^ 2 + ∫ y, g y ^ 2) := by
    have hsq := pow_le_pow_left₀ (integral_nonneg fun y => norm_nonneg (F j i y)) (hint₁ j i) 2
    exact (hsample j i).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num)) (hint₂ j i)) hA)
  calc
    _ ≤ ∑ k ∈ K, (9 * ∑ j : Fin 3, ∑ i : Fin 3, v k j i ^ 2) * w k :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hpointSum k) (hw k hk)
    _ = 9 * ∑ j : Fin 3, ∑ i : Fin 3, ∑ k ∈ K, v k j i ^ 2 * w k := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ ≤ 9 * ∑ _j : Fin 3, ∑ _i : Fin 3, A * (2 * (∫ y, g y) ^ 2 + ∫ y, g y ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hs j i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end NavierStokes
