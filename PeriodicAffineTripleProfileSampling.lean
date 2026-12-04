import PeriodicAffineFourierSampling

open MeasureTheory Set

namespace NavierStokes

private theorem affineTriple_sq_sum_le (u : Fin 3 → ℝ) :
    (∑ i : Fin 3, u i) ^ 2 ≤ 3 * ∑ i : Fin 3, u i ^ 2 := by
  simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) u (fun _ => (1 : ℝ))

set_option maxHeartbeats 6000000 in
/-- Sampling a sum of twenty-seven chart profiles is bounded by the
    corresponding sum of their spatial squared norms. -/
theorem sum_sq_affineScalarFourierTest_triple_family_le
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) (F : Fin 3 → Fin 3 → Fin 3 → Space → ℂ)
    (hF : ∀ j i h, Continuous (F j i h))
    (hsupport : ∀ j i h, tsupport (F j i h) ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Finset WaveVector) :
    (∑ k ∈ K, (∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3,
      ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center (F j i h) k‖) ^ 2) ≤
      27 * ∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3, (scale ^ 3 * ∫ y, ‖F j i h y‖ ^ 2) := by
  let v (k : WaveVector) (j i h : Fin 3) :=
    ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center (F j i h) k‖
  have hpoint (k : WaveVector) : (∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3, v k j i h) ^ 2 ≤
      27 * ∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3, v k j i h ^ 2 := by
    calc
      _ ≤ 3 * ∑ j : Fin 3, (∑ i : Fin 3, ∑ h : Fin 3, v k j i h) ^ 2 := affineTriple_sq_sum_le _
      _ ≤ 3 * ∑ j : Fin 3, (3 * ∑ i : Fin 3, (∑ h : Fin 3, v k j i h) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => affineTriple_sq_sum_le _) (by norm_num)
      _ ≤ 3 * ∑ j : Fin 3, (3 * ∑ i : Fin 3, (3 * ∑ h : Fin 3, v k j i h ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum fun i _ => affineTriple_sq_sum_le _
      _ = _ := by simp only [← Finset.mul_sum]; ring
  have hsample (j i h : Fin 3) : (∑ k ∈ K, v k j i h ^ 2) ≤
      scale ^ 3 * ∫ y, ‖F j i h y‖ ^ 2 :=
    sum_sq_affineScalarFourierTest_le hscale e hdet center corner (hF j i h) (hsupport j i h) K
  calc
    _ ≤ ∑ k ∈ K, 27 * ∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3, v k j i h ^ 2 :=
      Finset.sum_le_sum fun k _ => hpoint k
    _ = 27 * ∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3, ∑ k ∈ K, v k j i h ^ 2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ => hsample j i h)
      (by norm_num)

end NavierStokes
