import PeriodicAffineHighReceiverCell
import AnnularRecurrentCore

open MeasureTheory Set

namespace NavierStokes

/-- Counting the physical output modes cancels the affine volume factor
    in the actual cutoff receiver's Fourier square sum. -/
theorem sum_norm_affineHighOutputReceiver_le_of_annularChartEnergy
    {scale B A : ℝ} (hscale : 1 ≤ scale) (hB : 1 ≤ B) (hA : 0 ≤ A)
    (O : Finset WaveVector) (hO₀ : (0 : WaveVector) ∉ O)
    (hO : ∀ k ∈ O, frequencyMagnitude k ≤ B * scale)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {θ : Space → Space} (hθ : Continuous θ)
    (hCell : tsupport θ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (hEnergy : (∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2) ≤ A ^ 2) :
    (∑ k ∈ O, ‖affineHighOutputReceiver scale e center θ k‖) ≤ Real.sqrt ((5 * B) ^ 3) * A := by
  let v := affineHighOutputReceiver scale e center θ
  let Q := ∑ k ∈ O, ‖v k‖ ^ 2
  let W := ∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2
  have hs : 0 < scale := zero_lt_one.trans_le hscale
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hOsub : O ⊆ annularCutoffModes (B * scale) := fun k hk =>
    mem_annularCutoffModes.mpr ⟨fun h => hO₀ (h ▸ hk), hO k hk⟩
  have hcard : (O.card : ℝ) ≤ (5 * (B * scale)) ^ 3 :=
    (show (O.card : ℝ) ≤ (annularCutoffModes (B * scale)).card by
      exact_mod_cast Finset.card_le_card hOsub).trans
      (annularCutoffModes_card_le (one_le_mul_of_one_le_of_one_le hB hscale))
  have hnorm (k : WaveVector) : ‖v k‖ ^ 2 ≤ ∑ i : Fin 3, ‖v k i‖ ^ 2 := by
    let S := ∑ i : Fin 3, ‖v k i‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hVs : ‖v k‖ ≤ Real.sqrt S :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
        (Real.le_sqrt (norm_nonneg _) hS).mpr
          (Finset.single_le_sum (fun j _ => sq_nonneg ‖v k j‖) (Finset.mem_univ i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hVs 2).trans_eq (Real.sq_sqrt hS)
  have hQ : Q ≤ scale⁻¹ ^ 3 * A ^ 2 := by
    calc
      _ ≤ ∑ k ∈ O, ∑ i : Fin 3, ‖v k i‖ ^ 2 := Finset.sum_le_sum fun k _ => hnorm k
      _ = ∑ i : Fin 3, ∑ k ∈ O, ‖v k i‖ ^ 2 := Finset.sum_comm
      _ ≤ scale⁻¹ ^ 3 * W := by
        dsimp only [W]
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => sum_sq_norm_affineHighOutputReceiver_apply_le hs e hdet center corner hθ hCell O i
      _ ≤ _ := mul_le_mul_of_nonneg_left hEnergy (by positivity)
  have hQ₀ : 0 ≤ Q := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hSum := Real.sum_mul_le_sqrt_mul_sqrt O (fun _ => (1 : ℝ)) (fun k => ‖v k‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hSum
  calc
    _ ≤ Real.sqrt (O.card : ℝ) * Real.sqrt Q := hSum
    _ = Real.sqrt ((O.card : ℝ) * Q) := (Real.sqrt_mul (by positivity) _).symm
    _ ≤ Real.sqrt (((5 * (B * scale)) ^ 3) * (scale⁻¹ ^ 3 * A ^ 2)) :=
      Real.sqrt_le_sqrt (mul_le_mul hcard hQ hQ₀ (by positivity))
    _ = _ := by
      rw [show (5 * (B * scale)) ^ 3 * (scale⁻¹ ^ 3 * A ^ 2) = (5 * B) ^ 3 * A ^ 2 by
        field_simp [hs.ne']]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hA]

#print axioms sum_norm_affineHighOutputReceiver_le_of_annularChartEnergy

end NavierStokes
