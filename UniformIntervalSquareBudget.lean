import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Group.Basic

open MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A common pointwise bound gives the square budget used to construct
    physical source tests on every subwindow of a fixed regular interval. -/
theorem interval_norm_square_le_uniform_budget
    {E : Type*} [NormedAddCommGroup E] {a b r t C S : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hS : 0 ≤ S) (hwindow : b - a ≤ S)
    (z : ℝ → E) (hz : ContinuousOn z (Icc a b))
    (hbound : ∀ q ∈ Icc a b, ‖z q‖ ≤ C)
    (hr : r ∈ Icc a b) (ht : t ∈ Icc r b) :
    IntervalIntegrable (fun q => ‖z q‖ ^ 2) volume r t ∧
      (∫ q in r..t, ‖z q‖ ^ 2) ≤ C ^ 2 * S := by
  have hsub : Icc r t ⊆ Icc a b := Icc_subset_Icc hr.1 ht.2
  have hi : IntervalIntegrable (fun q => ‖z q‖ ^ 2) volume r t :=
    (((hz.mono hsub).norm).pow 2).intervalIntegrable_of_Icc ht.1
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ _q in r..t, C ^ 2 := by
      apply intervalIntegral.integral_mono_on ht.1 hi intervalIntegrable_const
      intro q hq
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound q (hsub hq)) 2
    _ = C ^ 2 * (t - r) := by simp [mul_comm]
    _ ≤ C ^ 2 * S := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
      linarith [hr.1, ht.2, hwindow]

/-- The same square budget in the half-open set form used by the
    physical source registry. -/
theorem intervalSet_norm_square_le_uniform_budget
    {E : Type*} [NormedAddCommGroup E] {a b r t C S : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hS : 0 ≤ S) (hwindow : b - a ≤ S)
    (z : ℝ → E) (hz : ContinuousOn z (Icc a b))
    (hbound : ∀ q ∈ Icc a b, ‖z q‖ ≤ C)
    (hr : r ∈ Icc a b) (ht : t ∈ Icc r b) :
    IntervalIntegrable (fun q => ‖z q‖ ^ 2) volume r t ∧
      (∫ q in Ioc r t, ‖z q‖ ^ 2) ≤ C ^ 2 * S := by
  obtain ⟨hi, hb⟩ := interval_norm_square_le_uniform_budget hab hC hS hwindow z hz hbound hr ht
  exact ⟨hi, by simpa only [intervalIntegral.integral_of_le ht.1] using hb⟩

end NavierStokes
