import PeriodicAffineHighDerivativeUniformBound

open MeasureTheory Set

namespace NavierStokes

/-- A finite family of uniformly bounded source components has a common
    scaled square bound, with the explicit cardinality factor. -/
theorem scaled_norm_finite_bundle_sq_le
    {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    (I : Finset ι) (G : ι → E) {a D Z : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (hG : ∀ q ∈ I, a ^ 2 * ‖G q‖ ^ 2 ≤ D * Z ^ 2) :
    a ^ 2 * ‖∑ q ∈ I, G q‖ ^ 2 ≤ (I.card : ℝ) ^ 2 * D * Z ^ 2 := by
  have hcomponent (q : ι) (hq : q ∈ I) : a * ‖G q‖ ≤ Real.sqrt D * Z := by
    have hsq : (a * ‖G q‖) ^ 2 ≤ (Real.sqrt D * Z) ^ 2 := by
      simpa only [mul_pow, Real.sq_sqrt hD] using hG q hq
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hZ)
  have hsum : a * ‖∑ q ∈ I, G q‖ ≤ (I.card : ℝ) * (Real.sqrt D * Z) := by
    calc
      _ ≤ a * ∑ q ∈ I, ‖G q‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha
      _ = ∑ q ∈ I, a * ‖G q‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _q ∈ I, Real.sqrt D * Z := Finset.sum_le_sum hcomponent
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = (a * ‖∑ q ∈ I, G q‖) ^ 2 := by ring
    _ ≤ ((I.card : ℝ) * (Real.sqrt D * Z)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ha (norm_nonneg _)) hsum 2
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hD]; ring

end NavierStokes
