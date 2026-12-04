import MetricWeakThreeWorkCrossing
import ContinuousResidualFirstHit

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A first-crossing window either carries source work or contains a
    first running-work hit for one of the two residuals. -/
theorem exists_scalar_source_or_residual_detector_crossing
    {a b κ frontier cap : ℝ} (hab : a < b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap)
    (c source shell leak : ℝ → ℝ) (hc : ContinuousOn c (Icc a b))
    (hdecay : ∀ t ∈ Icc a b, ‖c t‖ ≤ cap * Real.exp (-κ * (b - t)))
    (hhit : frontier ≤ |c b|)
    (hbalance : ∀ q ∈ Ioo a b, c b - c q = ∫ t in q..b, source t + (shell t + leak t))
    (hsource : ContinuousOn source (Icc a b))
    (hshell : ContinuousOn shell (Icc a b)) (hleak : ContinuousOn leak (Icc a b)) :
    frontier / 2 ≤ |c a| ∨
      ∃ q ∈ Ioo a b, |c q| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |c t|) ∧
        b - q ≤ Real.log (2 * cap / frontier) / κ ∧
        (frontier / 4 ≤ |∫ t in q..b, source t| ∨
          (∃ v ∈ Ioo q b, |∫ t in q..v, shell t| = frontier / 16 ∧
            ∀ t ∈ Ico q v, |∫ s in q..t, shell s| < frontier / 16) ∨
          (∃ v ∈ Ioo q b, |∫ t in q..v, leak t| = frontier / 16 ∧
            ∀ t ∈ Ico q v, |∫ s in q..t, leak s| < frontier / 16)) := by
  obtain hreset | ⟨q, hq, hhalf, hafter, hwindow, hbranch⟩ :=
    exists_scalar_source_or_two_residual_first_crossing hab hκ hfrontier hcap c source shell leak
      hc hdecay hhit hbalance (hsource.intervalIntegrable_of_Icc hab.le)
      (hshell.intervalIntegrable_of_Icc hab.le) (hleak.intervalIntegrable_of_Icc hab.le)
  · exact Or.inl hreset
  · refine Or.inr ⟨q, hq, hhalf, hafter, hwindow, ?_⟩
    rcases hbranch with hsourceWork | hshellWork | hleakWork
    · exact Or.inl hsourceWork
    · right
      left
      apply exists_first_continuousResidual_work_crossing hq.2.le (by positivity)
        shell (hshell.mono (Icc_subset_Icc_left hq.1.le))
      linarith
    · right
      right
      apply exists_first_continuousResidual_work_crossing hq.2.le (by positivity)
        leak (hleak.mono (Icc_subset_Icc_left hq.1.le))
      linarith

end NavierStokes
