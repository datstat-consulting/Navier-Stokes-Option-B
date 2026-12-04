import PairedResidualWorkRegistries
import IntervalWorkSplit

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- Preselect shell and leakage registries, then convert any parent-or-
    combined-residual alternative on a restarted interval into a parent or
    an earlier recorded residual hit. -/
theorem exists_registries_for_parent_or_combined_residual
    {a b frontier : ℝ} (hab : a < b) (hfrontier : 0 < frontier)
    (parent : ℝ → Prop) (shell leak : ℝ → ℝ)
    (hshell : ContinuousOn shell (Icc a b)) (hleak : ContinuousOn leak (Icc a b)) :
    ∃ (shellAnchors leakAnchors : Finset ℝ)
      (shellRecords leakRecords : Finset (ℝ × ℝ)),
      ∀ r ∈ Ioo a b,
        (parent r ∨ frontier / 4 ≤ |∫ t in r..b, shell t + leak t|) →
        parent r ∨
          (∃ s ∈ shellAnchors, ∃ q ∈ Ioo r b, (s, q) ∈ shellRecords ∧
            frontier / 32 ≤ |∫ t in r..q, shell t|) ∨
          (∃ s ∈ leakAnchors, ∃ q ∈ Ioo r b, (s, q) ∈ leakRecords ∧
            frontier / 32 ≤ |∫ t in r..q, leak t|) := by
  obtain ⟨shellAnchors, leakAnchors, shellRecords, leakRecords, hregistry⟩ :=
    exists_pairedResidual_work_registries hab.le hfrontier shell leak hshell hleak
  refine ⟨shellAnchors, leakAnchors, shellRecords, leakRecords, ?_⟩
  intro r hr hbranch
  rcases hbranch with hparent | hresidual
  · exact Or.inl hparent
  · right
    have hs : IntervalIntegrable shell volume r b :=
      (hshell.mono (Icc_subset_Icc_left hr.1.le)).intervalIntegrable_of_Icc hr.2.le
    have hl : IntervalIntegrable leak volume r b :=
      (hleak.mono (Icc_subset_Icc_left hr.1.le)).intervalIntegrable_of_Icc hr.2.le
    have hsplit := interval_work_sum_split hs hl hresidual
    have hsplit' : frontier / 8 ≤ |∫ t in r..b, shell t| ∨
        frontier / 8 ≤ |∫ t in r..b, leak t| := by
      simpa only [div_div, show (4 : ℝ) * 2 = 8 by norm_num] using hsplit
    rcases hsplit' with hshellWork | hleakWork
    · exact Or.inl ((hregistry r ⟨hr.1.le, hr.2.le⟩ b ⟨hr.2.le, le_rfl⟩).1 hshellWork)
    · exact Or.inr ((hregistry r ⟨hr.1.le, hr.2.le⟩ b ⟨hr.2.le, le_rfl⟩).2 hleakWork)

end NavierStokes
