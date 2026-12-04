import PeriodicSourceOutputProfileBound
import PeriodicAffineSourceProfileBound
import PeriodicZeroOutputSourceBound

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- Pointwise domination by two kernels gives a bound for the finite source
    test, without requiring either kernel to be a Fourier multiplier. -/
theorem norm_sq_finitePeriodicSourceTest_le_two_parts
    {scale : ℝ} (hscale : 0 < scale) (J : Finset PeriodicSourceIndex)
    (hJ : ∀ z ∈ J, z.1.1 ≠ 0 ∧ z.2.1 ≠ 0)
    (H H₁ H₂ : PeriodicSourceIndex → ℂ)
    (hH : ∀ z ∈ J, ‖H z‖ ≤ ‖H₁ z‖ + ‖H₂ z‖) :
    ‖finitePeriodicSourceTest scale J H‖ ^ 2 ≤
      2 * (‖finitePeriodicSourceTest scale J H₁‖ ^ 2 +
        ‖finitePeriodicSourceTest scale J H₂‖ ^ 2) := by
  rw [norm_sq_finitePeriodicSourceTest hscale J hJ H,
    norm_sq_finitePeriodicSourceTest hscale J hJ H₁,
    norm_sq_finitePeriodicSourceTest hscale J hJ H₂]
  have hpoint (z : PeriodicSourceIndex) (hz : z ∈ J) :
      ‖H z‖ ^ 2 / (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2) ≤
      2 * (‖H₁ z‖ ^ 2 / (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2) +
        ‖H₂ z‖ ^ 2 / (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)) := by
    have hs := pow_le_pow_left₀ (norm_nonneg (H z)) (hH z hz) 2
    have ht : ‖H z‖ ^ 2 ≤ 2 * (‖H₁ z‖ ^ 2 + ‖H₂ z‖ ^ 2) := by
      nlinarith [sq_nonneg (‖H₁ z‖ - ‖H₂ z‖)]
    calc
      _ ≤ 2 * (‖H₁ z‖ ^ 2 + ‖H₂ z‖ ^ 2) /
          (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2) :=
        div_le_div_of_nonneg_right ht (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ scale ^ 2 * (∑ z ∈ J, 2 * (‖H₁ z‖ ^ 2 /
          (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2) +
        ‖H₂ z‖ ^ 2 / (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) (sq_nonneg _)
    _ = _ := by
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      ring

/-- The squared norm splits exactly across a finite partition of the input
    pairs, including the zero-output pairs. -/
theorem norm_sq_finitePeriodicSourceTest_filter_split
    {scale : ℝ} (hscale : 0 < scale) (J : Finset PeriodicSourceIndex)
    (hJ : ∀ z ∈ J, z.1.1 ≠ 0 ∧ z.2.1 ≠ 0) (H : PeriodicSourceIndex → ℂ)
    (p : PeriodicSourceIndex → Prop) [DecidablePred p] :
    ‖finitePeriodicSourceTest scale J H‖ ^ 2 =
      ‖finitePeriodicSourceTest scale (J.filter p) H‖ ^ 2 +
      ‖finitePeriodicSourceTest scale (J.filter fun z => ¬ p z) H‖ ^ 2 := by
  rw [norm_sq_finitePeriodicSourceTest hscale J hJ H,
    norm_sq_finitePeriodicSourceTest hscale (J.filter p)
      (fun z hz => hJ z (Finset.mem_filter.mp hz).1) H,
    norm_sq_finitePeriodicSourceTest hscale (J.filter fun z => ¬ p z)
      (fun z hz => hJ z (Finset.mem_filter.mp hz).1) H,
    ← mul_add]
  congr 1
  exact (Finset.sum_filter_add_sum_filter_not J p _).symm

end NavierStokes
