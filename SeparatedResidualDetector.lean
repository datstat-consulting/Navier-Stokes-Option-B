import ContinuousResidualFirstHit

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- Separate shell and leakage work charges each yield a first running-work
    hit on the same interval, at half the smaller charge threshold. -/
theorem first_continuousResidual_hit_of_separated_work
    {a b frontier : ℝ} (hab : a < b) (hfrontier : 0 < frontier)
    (shell leak : ℝ → ℝ) (hshell : ContinuousOn shell (Icc a b))
    (hleak : ContinuousOn leak (Icc a b))
    (hcharge : frontier / 8 ≤ |∫ t in a..b, shell t| ∨
      frontier / 8 ≤ |∫ t in a..b, leak t|) :
    (∃ q ∈ Ioo a b, |∫ t in a..q, shell t| = frontier / 16 ∧
      ∀ t ∈ Ico a q, |∫ s in a..t, shell s| < frontier / 16) ∨
    (∃ q ∈ Ioo a b, |∫ t in a..q, leak t| = frontier / 16 ∧
      ∀ t ∈ Ico a q, |∫ s in a..t, leak s| < frontier / 16) := by
  rcases hcharge with hs | hl
  · left
    apply exists_first_continuousResidual_work_crossing hab.le (by positivity) shell hshell
    linarith
  · right
    apply exists_first_continuousResidual_work_crossing hab.le (by positivity) leak hleak
    linarith

end NavierStokes
