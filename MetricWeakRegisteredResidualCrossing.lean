import MetricWeakThreeWorkCrossing
import PairedResidualWorkRegistries

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- Fix both residual registries before the backward crossing. A charged
    crossing either reaches the source term or selects an earlier recorded
    shell or leakage event. -/
theorem exists_scalar_source_or_registered_residual_crossing
    {a b κ frontier cap : ℝ} (hab : a < b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap)
    (c source shell leak : ℝ → ℝ) (hc : ContinuousOn c (Icc a b))
    (hdecay : ∀ t ∈ Icc a b, ‖c t‖ ≤ cap * Real.exp (-κ * (b - t)))
    (hhit : frontier ≤ |c b|)
    (hbalance : ∀ q ∈ Ioo a b, c b - c q = ∫ t in q..b, source t + (shell t + leak t))
    (hsource : IntervalIntegrable source volume a b)
    (hshell : ContinuousOn shell (Icc a b)) (hleak : ContinuousOn leak (Icc a b)) :
    ∃ (shellAnchors leakAnchors : Finset ℝ)
      (shellRecords leakRecords : Finset (ℝ × ℝ)),
      frontier / 2 ≤ |c a| ∨
        ∃ r ∈ Ioo a b, |c r| = frontier / 2 ∧
          (∀ t ∈ Ioc r b, frontier / 2 < |c t|) ∧
          b - r ≤ Real.log (2 * cap / frontier) / κ ∧
          (frontier / 4 ≤ |∫ t in r..b, source t| ∨
            (∃ s ∈ shellAnchors, ∃ q ∈ Ioo r b, (s, q) ∈ shellRecords ∧
              frontier / 32 ≤ |∫ t in r..q, shell t|) ∨
            (∃ s ∈ leakAnchors, ∃ q ∈ Ioo r b, (s, q) ∈ leakRecords ∧
              frontier / 32 ≤ |∫ t in r..q, leak t|)) := by
  obtain ⟨shellAnchors, leakAnchors, shellRecords, leakRecords, hregistries⟩ :=
    exists_pairedResidual_work_registries hab.le hfrontier shell leak hshell hleak
  refine ⟨shellAnchors, leakAnchors, shellRecords, leakRecords, ?_⟩
  obtain hreset | ⟨r, hr, hhalf, hafter, hwindow, hbranch⟩ :=
    exists_scalar_source_or_two_residual_first_crossing hab hκ hfrontier hcap c source shell leak
      hc hdecay hhit hbalance hsource (hshell.intervalIntegrable_of_Icc hab.le)
      (hleak.intervalIntegrable_of_Icc hab.le)
  · exact Or.inl hreset
  · refine Or.inr ⟨r, hr, hhalf, hafter, hwindow, ?_⟩
    rcases hbranch with hsourceWork | hshellWork | hleakWork
    · exact Or.inl hsourceWork
    · exact Or.inr (Or.inl ((hregistries r ⟨hr.1.le, hr.2.le⟩ b ⟨hr.2.le, le_rfl⟩).1 hshellWork))
    · exact Or.inr (Or.inr ((hregistries r ⟨hr.1.le, hr.2.le⟩ b ⟨hr.2.le, le_rfl⟩).2 hleakWork))

end NavierStokes
