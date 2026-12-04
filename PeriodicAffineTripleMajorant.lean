import PeriodicAffineTripleProfileSampling

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- A common spatial majorant bounds all twenty-seven sampled profiles. -/
theorem sum_sq_affineTripleProfile_le_majorant
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) (F : Fin 3 → Fin 3 → Fin 3 → Space → ℂ) (g : Space → ℝ)
    (hF : ∀ j i h, Continuous (F j i h)) (hFc : ∀ j i h, HasCompactSupport (F j i h))
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hsupport : ∀ j i h, tsupport (F j i h) ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (hpoint : ∀ j i h y, ‖F j i h y‖ ≤ g y) (K : Finset WaveVector) :
    (∑ k ∈ K, (∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3,
      ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center (F j i h) k‖) ^ 2) ≤
      729 * scale ^ 3 * ∫ y, g y ^ 2 := by
  have hgInt : Integrable (fun y => g y ^ 2) := by
    apply (hg.pow 2).integrable_of_hasCompactSupport
    apply hgc.mono'
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hFInt (j i h : Fin 3) : Integrable (fun y => ‖F j i h y‖ ^ 2) := by
    apply ((hF j i h).norm.pow 2).integrable_of_hasCompactSupport
    apply (hFc j i h).mono'
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hint (j i h : Fin 3) : (∫ y, ‖F j i h y‖ ^ 2) ≤ ∫ y, g y ^ 2 := by
    apply integral_mono (hFInt j i h) hgInt
    intro y
    exact pow_le_pow_left₀ (norm_nonneg _) (hpoint j i h y) 2
  have hs := sum_sq_affineScalarFourierTest_triple_family_le hscale e hdet center corner F hF hsupport K
  calc
    _ ≤ 27 * ∑ j : Fin 3, ∑ i : Fin 3, ∑ h : Fin 3, (scale ^ 3 * ∫ y, ‖F j i h y‖ ^ 2) := hs
    _ ≤ 27 * ∑ _j : Fin 3, ∑ _i : Fin 3, ∑ _h : Fin 3, (scale ^ 3 * ∫ y, g y ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_left (hint j i h) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end NavierStokes
