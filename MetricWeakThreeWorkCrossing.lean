import MetricWeakSourceCrossing
import IntervalWorkSplit

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A backward half-frontier crossing detects source work or one of two
    separately integrable residual works. -/
theorem exists_scalar_source_or_two_residual_first_crossing
    {a b κ frontier cap : ℝ} (hab : a < b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap)
    (c source shell leak : ℝ → ℝ) (hc : ContinuousOn c (Icc a b))
    (hdecay : ∀ t ∈ Icc a b, ‖c t‖ ≤ cap * Real.exp (-κ * (b - t)))
    (hhit : frontier ≤ |c b|)
    (hbalance : ∀ q ∈ Ioo a b, c b - c q = ∫ t in q..b, source t + (shell t + leak t))
    (hsource : IntervalIntegrable source volume a b)
    (hshell : IntervalIntegrable shell volume a b) (hleak : IntervalIntegrable leak volume a b) :
    frontier / 2 ≤ |c a| ∨
      ∃ q ∈ Ioo a b, |c q| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |c t|) ∧
        b - q ≤ Real.log (2 * cap / frontier) / κ ∧
        (frontier / 4 ≤ |∫ t in q..b, source t| ∨
          frontier / 8 ≤ |∫ t in q..b, shell t| ∨ frontier / 8 ≤ |∫ t in q..b, leak t|) := by
  obtain hreset | ⟨q, hq, hhalf, hafter, hwindow, hbranch⟩ :=
    exists_scalar_source_or_leakage_first_crossing hab hκ hfrontier hcap c source (shell + leak)
      hc hdecay hhit hbalance hsource (hshell.add hleak)
  · exact Or.inl hreset
  · refine Or.inr ⟨q, hq, hhalf, hafter, hwindow, ?_⟩
    rcases hbranch with hsourceWork | hresidual
    · exact Or.inl hsourceWork
    · right
      have hs : IntervalIntegrable shell volume q b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hq.2.le).mpr
          (((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hshell).mono_set
            (Icc_subset_Icc_left hq.1.le))
      have hl : IntervalIntegrable leak volume q b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hq.2.le).mpr
          (((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hleak).mono_set
            (Icc_subset_Icc_left hq.1.le))
      have hsplit := interval_work_sum_split hs hl hresidual
      simpa only [div_div, show (4 : ℝ) * 2 = 8 by norm_num] using hsplit

end NavierStokes
