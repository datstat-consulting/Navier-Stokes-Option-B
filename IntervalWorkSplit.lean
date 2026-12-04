import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory

namespace NavierStokes

/-- A charged sum of two time works gives at least half the charge to
    one of them. -/
theorem interval_work_sum_split
    {a b threshold : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hwork : threshold ≤ |∫ t in a..b, f t + g t|) :
    threshold / 2 ≤ |∫ t in a..b, f t| ∨ threshold / 2 ≤ |∫ t in a..b, g t| := by
  rw [intervalIntegral.integral_add hf hg] at hwork
  have htriangle := abs_add_le (∫ t in a..b, f t) (∫ t in a..b, g t)
  by_cases hfwork : threshold / 2 ≤ |∫ t in a..b, f t|
  · exact Or.inl hfwork
  · right
    have hn : |∫ t in a..b, f t| < threshold / 2 := lt_of_not_ge hfwork
    linarith only [hwork, htriangle, hn]

end NavierStokes
