import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory

namespace NavierStokes

/-- Reorder the five-term leakage and forcing in a terminal-zero weak
    balance without discarding any of the three time works. -/
theorem scalar_forced_metric_balance_transposition
    {r b endpoint : ℝ} (l₁ l₂ l₃ l₄ l₅ source forcing : ℝ → ℝ)
    (hL : IntervalIntegrable (fun t => l₁ t + l₂ t - l₃ t - l₄ t - l₅ t) volume r b)
    (hS : IntervalIntegrable source volume r b) (hF : IntervalIntegrable forcing volume r b)
    (hweak : -endpoint = ∫ t in r..b,
      (l₁ t + l₂ t - l₃ t - l₄ t - forcing t + source t - l₅ t)) :
    (∫ t in r..b, forcing t) = endpoint +
      (∫ t in r..b, l₁ t + l₂ t - l₃ t - l₄ t - l₅ t) + ∫ t in r..b, source t := by
  have heq : (∫ t in r..b, (l₁ t + l₂ t - l₃ t - l₄ t - forcing t + source t - l₅ t)) =
      ∫ t in r..b, (l₁ t + l₂ t - l₃ t - l₄ t - l₅ t + source t) - forcing t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    ring
  rw [heq, intervalIntegral.integral_sub (hL.add hS) hF, intervalIntegral.integral_add hL hS] at hweak
  linarith only [hweak]

end NavierStokes
