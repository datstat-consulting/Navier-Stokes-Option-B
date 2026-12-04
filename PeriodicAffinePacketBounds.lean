import PeriodicAffineResidualSource
import PeriodicFiniteSourceTest

open MeasureTheory Set

namespace NavierStokes

/-- The linear Taylor remainder estimate is uniform in the chart center. -/
theorem norm_modeCharacterTaylorRemainder_le (n : WaveVector) (center z : Space) :
    ‖modeCharacterTaylorRemainder n center (center + z)‖ ≤
      2 + ‖modePhase n‖ * ‖z‖ := by
  unfold modeCharacterTaylorRemainder
  have h := norm_sub_le (modeCharacter n (center + z) - modeCharacter n center)
    (modeCharacter n center * modePhase n ((center + z) - center))
  have h' := norm_sub_le (modeCharacter n (center + z)) (modeCharacter n center)
  have hp := (modePhase n).le_opNorm z
  simp only [add_sub_cancel_left, norm_mul, norm_modeCharacter, one_mul] at h h' ⊢
  linarith

/-- A uniform coefficient bound gives a finite source-test bound. -/
theorem norm_finitePeriodicSourceTest_le_coefficients
    (J : Finset PeriodicSourceIndex) (hJ : ∀ z ∈ J, z.1.1 ≠ 0 ∧ z.2.1 ≠ 0)
    (H : PeriodicSourceIndex → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hH : ∀ z ∈ J, ‖H z‖ ≤ A) :
    ‖finitePeriodicSourceTest 1 J H‖ ≤ A * Real.sqrt
      (∑ z ∈ J, (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹) := by
  let W (z : PeriodicSourceIndex) :=
    (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹
  let Z := ∑ z ∈ J, W z
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => by dsimp only [W]; positivity
  change ‖finitePeriodicSourceTest 1 J H‖ ≤ A * Real.sqrt Z
  apply le_of_sq_le_sq _ (mul_nonneg hA (Real.sqrt_nonneg _))
  rw [norm_sq_finitePeriodicSourceTest zero_lt_one J hJ, one_pow, one_mul,
    mul_pow, Real.sq_sqrt hZ]
  calc
    _ ≤ ∑ z ∈ J, A ^ 2 * W z := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hH z hz) 2)
        (by positivity)
    _ = _ := (Finset.mul_sum _ _ _).symm

end NavierStokes
