import PeriodicAffineWeightedFourierSampling

open MeasureTheory Set

namespace NavierStokes

private theorem affineWeightedTriple_sq_sum_le (u : Fin 3 → ℝ) :
    (∑ i : Fin 3, u i) ^ 2 ≤ 3 * ∑ i : Fin 3, u i ^ 2 := by
  simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) u (fun _ => (1 : ℝ))

set_option maxHeartbeats 8000000 in
/-- The inverse-square weighted sum of twenty-seven sampled profiles is
    controlled by a common spatial L¹ and L² majorant. -/
theorem sum_inv_frequency_sq_affineTripleProfile_le_majorant
    {scale : ℝ} (hscale : 1 ≤ scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) (F : Fin 3 → Fin 3 → Fin 3 → Space → ℂ) (g : Space → ℝ)
    (hF : ∀ j i h, Continuous (F j i h)) (hFc : ∀ j i h, HasCompactSupport (F j i h))
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hsupport : ∀ j i h, tsupport (F j i h) ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (hpoint : ∀ j i h y, ‖F j i h y‖ ≤ g y) (K : Finset WaveVector) :
    (∑ k ∈ K, (∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3,
      ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center (F j i h) k‖) ^ 2 *
        (frequencyMagnitude k ^ 2)⁻¹) ≤
      729 * scale * (2 * (∫ y, g y) ^ 2 + ∫ y, g y ^ 2) := by
  let v (k : WaveVector) (j i h : Fin 3) :=
    ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center (F j i h) k‖
  let w (k : WaveVector) := (frequencyMagnitude k ^ 2)⁻¹
  have hw (k : WaveVector) : 0 ≤ w k := inv_nonneg.mpr (sq_nonneg _)
  have hpointSum (k : WaveVector) : (∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3, v k j i h) ^ 2 ≤
      27 * ∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3, v k j i h ^ 2 := by
    calc
      _ ≤ 3 * ∑ j : Fin 3, (∑ i : Fin 3, ∑ h : Fin 3, v k j i h) ^ 2 := affineWeightedTriple_sq_sum_le _
      _ ≤ 3 * ∑ j : Fin 3, (3 * ∑ i : Fin 3, (∑ h : Fin 3, v k j i h) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => affineWeightedTriple_sq_sum_le _) (by norm_num)
      _ ≤ 3 * ∑ j : Fin 3, (3 * ∑ i : Fin 3, (3 * ∑ h : Fin 3, v k j i h ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum fun i _ => affineWeightedTriple_sq_sum_le _
      _ = _ := by simp only [← Finset.mul_sum]; ring
  have hgInt : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hgSqInt : Integrable (fun y => g y ^ 2) := by
    apply (hg.pow 2).integrable_of_hasCompactSupport
    apply hgc.mono'
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hFInt (j i h : Fin 3) : Integrable (fun y => ‖F j i h y‖) :=
    ((hF j i h).integrable_of_hasCompactSupport (hFc j i h)).norm
  have hFSqInt (j i h : Fin 3) : Integrable (fun y => ‖F j i h y‖ ^ 2) := by
    apply ((hF j i h).norm.pow 2).integrable_of_hasCompactSupport
    apply (hFc j i h).mono'
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hint₁ (j i h : Fin 3) : (∫ y, ‖F j i h y‖) ≤ ∫ y, g y :=
    integral_mono (hFInt j i h) hgInt (hpoint j i h)
  have hint₂ (j i h : Fin 3) : (∫ y, ‖F j i h y‖ ^ 2) ≤ ∫ y, g y ^ 2 := by
    apply integral_mono (hFSqInt j i h) hgSqInt
    intro y
    exact pow_le_pow_left₀ (norm_nonneg _) (hpoint j i h y) 2
  have hsample (j i h : Fin 3) : (∑ k ∈ K, v k j i h ^ 2 * w k) ≤
      2 * scale * (∫ y, g y) ^ 2 + scale * ∫ y, g y ^ 2 := by
    have hs := sum_inv_frequency_sq_affineScalarFourierTest_le hscale e hdet center corner
      (hF j i h) (hsupport j i h) K
    have hsq := pow_le_pow_left₀ (integral_nonneg fun y => norm_nonneg (F j i h y)) (hint₁ j i h) 2
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity))
      (mul_le_mul_of_nonneg_left (hint₂ j i h) (by positivity)))
  calc
    _ ≤ ∑ k ∈ K, (27 * ∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3, v k j i h ^ 2) * w k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hpointSum k) (hw k)
    _ = 27 * ∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3, ∑ k ∈ K, v k j i h ^ 2 * w k := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ 27 * ∑ _j : Fin 3, ∑ _i : Fin 3, ∑ _h : Fin 3,
        (2 * scale * (∫ y, g y) ^ 2 + scale * ∫ y, g y ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ => hsample j i h
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end NavierStokes
