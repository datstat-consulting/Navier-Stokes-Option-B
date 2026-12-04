import TerminalFourier

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A continuous signed residual with strict terminal charge has a first
    positive running-work crossing strictly before the terminal time. -/
theorem exists_first_continuousResidual_work_crossing
    {a b threshold : ℝ} (hab : a ≤ b) (hthreshold : 0 < threshold)
    (work : ℝ → ℝ) (hwork : ContinuousOn work (Icc a b))
    (hterminal : threshold < |∫ t in a..b, work t|) :
    ∃ q ∈ Ioo a b, |∫ t in a..q, work t| = threshold ∧
      ∀ t ∈ Ico a q, |∫ s in a..t, work s| < threshold := by
  let run (q : ℝ) := ∫ t in a..q, work t
  have hi : IntervalIntegrable work volume a b := hwork.intervalIntegrable_of_Icc hab
  have hc : ContinuousOn run (Icc a b) := by
    simpa only [run, uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc : a ∈ uIcc a b)
  have hstart : |run a| < threshold := by simpa only [run, intervalIntegral.integral_same, abs_zero] using hthreshold
  obtain ⟨q, hq, hhit, hbefore⟩ := exists_first_crossing hab hc.abs hstart hterminal.le
  have hqb : q < b := by
    by_contra h
    have heq : q = b := le_antisymm hq.2 (le_of_not_gt h)
    have h' : threshold < |run b| := hterminal
    rw [← heq, hhit] at h'
    exact (lt_irrefl threshold h')
  exact ⟨q, ⟨hq.1, hqb⟩, hhit, hbefore⟩

end NavierStokes
