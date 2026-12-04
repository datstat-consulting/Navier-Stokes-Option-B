import ContinuousWorkFamilyRestartRegistries
import IntervalWorkSplit

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- Preselect finite shell and leakage registries for an entire uniformly
    bounded family, then resolve any parent-or-residual alternative. -/
theorem exists_family_registries_for_parent_or_combined_residual
    {ι : Type*} {a b frontier B : ℝ} (hab : a < b) (hfrontier : 0 < frontier) (hB : 0 ≤ B)
    (parent : ι → ℝ → Prop) (shell leak : ι → ℝ → ℝ)
    (hshell : ∀ i, ContinuousOn (shell i) (Icc a b)) (hleak : ∀ i, ContinuousOn (leak i) (Icc a b))
    (hboundShell : ∀ i t, t ∈ Icc a b → ‖shell i t‖ ≤ B)
    (hboundLeak : ∀ i t, t ∈ Icc a b → ‖leak i t‖ ≤ B) :
    ∃ (shellLabels leakLabels : Finset ι)
      (shellAnchors : shellLabels → Finset ℝ) (shellRecords : shellLabels → Finset (ℝ × ℝ))
      (leakAnchors : leakLabels → Finset ℝ) (leakRecords : leakLabels → Finset (ℝ × ℝ)),
      ∀ j r, r ∈ Ioo a b →
        (parent j r ∨ frontier / 4 ≤ |∫ t in r..b, shell j t + leak j t|) →
        parent j r ∨
          (∃ i : shellLabels, ∃ s ∈ shellAnchors i, ∃ q ∈ Ioo r b, (s, q) ∈ shellRecords i ∧
            frontier / 64 ≤ |∫ t in r..q, shell j t|) ∨
          (∃ i : leakLabels, ∃ s ∈ leakAnchors i, ∃ q ∈ Ioo r b, (s, q) ∈ leakRecords i ∧
            frontier / 64 ≤ |∫ t in r..q, leak j t|) := by
  have hε : 0 < frontier / 64 := by positivity
  have hδ : 0 < frontier / 128 := by positivity
  have hgap : 2 * (frontier / 64) < frontier / 16 := by linarith
  obtain ⟨shellLabels, shellAnchors, shellRecords, hsreg⟩ :=
    exists_continuousBoundedWorkFamily_restart_registries hab.le hε hδ hgap hB shell hshell hboundShell
  obtain ⟨leakLabels, leakAnchors, leakRecords, hlreg⟩ :=
    exists_continuousBoundedWorkFamily_restart_registries hab.le hε hδ hgap hB leak hleak hboundLeak
  refine ⟨shellLabels, leakLabels, shellAnchors, shellRecords, leakAnchors, leakRecords, ?_⟩
  intro j r hr hbranch
  rcases hbranch with hparent | hresidual
  · exact Or.inl hparent
  · right
    have hs : IntervalIntegrable (shell j) volume r b :=
      ((hshell j).mono (Icc_subset_Icc_left hr.1.le)).intervalIntegrable_of_Icc hr.2.le
    have hl : IntervalIntegrable (leak j) volume r b :=
      ((hleak j).mono (Icc_subset_Icc_left hr.1.le)).intervalIntegrable_of_Icc hr.2.le
    have hsplit := interval_work_sum_split hs hl hresidual
    have hsplit' : frontier / 8 ≤ |∫ t in r..b, shell j t| ∨
        frontier / 8 ≤ |∫ t in r..b, leak j t| := by
      simpa only [div_div, show (4 : ℝ) * 2 = 8 by norm_num] using hsplit
    rcases hsplit' with hshellWork | hleakWork
    · left
      have hcharge : frontier / 16 + 2 * (frontier / 128) < |∫ t in r..b, shell j t| := by linarith
      obtain ⟨i, s, hs, q, hq, hrecord, hmass⟩ := hsreg j r ⟨hr.1.le, hr.2.le⟩ b ⟨hr.2.le, le_rfl⟩ hcharge
      refine ⟨i, s, hs, q, hq, hrecord, ?_⟩
      linarith
    · right
      have hcharge : frontier / 16 + 2 * (frontier / 128) < |∫ t in r..b, leak j t| := by linarith
      obtain ⟨i, s, hs, q, hq, hrecord, hmass⟩ := hlreg j r ⟨hr.1.le, hr.2.le⟩ b ⟨hr.2.le, le_rfl⟩ hcharge
      refine ⟨i, s, hs, q, hq, hrecord, ?_⟩
      linarith

end NavierStokes
