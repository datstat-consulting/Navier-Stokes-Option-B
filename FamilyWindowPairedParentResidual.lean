import ContinuousPairedWorkFamily
import IntervalWorkSplit

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- One finite menu per residual family resolves every parent-or-residual
    alternative on every subwindow of the fixed regular interval. -/
theorem exists_paired_family_registries_for_window_parent_or_residual
    {ι : Type*} {a b frontier B : ℝ} (hab : a ≤ b) (hfrontier : 0 < frontier) (hB : 0 ≤ B)
    (parent : ι → ℝ → ℝ → Prop) (shell leak : ι → ℝ → ℝ)
    (hshell : ∀ i, ContinuousOn (shell i) (Icc a b)) (hleak : ∀ i, ContinuousOn (leak i) (Icc a b))
    (hboundShell : ∀ i t, t ∈ Icc a b → ‖shell i t‖ ≤ B)
    (hboundLeak : ∀ i t, t ∈ Icc a b → ‖leak i t‖ ≤ B) :
    ∃ (shellLabels leakLabels : Finset ι)
      (shellAnchors : shellLabels → Finset ℝ) (shellRecords : shellLabels → Finset (ℝ × ℝ))
      (leakAnchors : leakLabels → Finset ℝ) (leakRecords : leakLabels → Finset (ℝ × ℝ)),
      ∀ j r t, r ∈ Icc a b → t ∈ Icc r b → r < t →
        (parent j r t ∨ frontier / 4 ≤ |∫ q in r..t, shell j q + leak j q|) →
        parent j r t ∨
          (∃ i : shellLabels, ∃ s ∈ shellAnchors i, ∃ q ∈ Ioo r t, (s, q) ∈ shellRecords i ∧
            (frontier / 64 ≤ |∫ v in r..q, shell i v|) ∧
            frontier / 64 ≤ |∫ v in r..q, shell j v|) ∨
          (∃ i : leakLabels, ∃ s ∈ leakAnchors i, ∃ q ∈ Ioo r t, (s, q) ∈ leakRecords i ∧
            (frontier / 64 ≤ |∫ v in r..q, leak i v|) ∧
            frontier / 64 ≤ |∫ v in r..q, leak j v|) := by
  have hε : 0 < frontier / 64 := by positivity
  have hδ : 0 < frontier / 128 := by positivity
  have hgap : 2 * (frontier / 64) < frontier / 16 := by linarith
  obtain ⟨shellLabels, shellAnchors, shellRecords, hsreg⟩ :=
    exists_continuousPairedWorkFamily_restart_registries hab hε hδ hgap hB shell hshell hboundShell
  obtain ⟨leakLabels, leakAnchors, leakRecords, hlreg⟩ :=
    exists_continuousPairedWorkFamily_restart_registries hab hε hδ hgap hB leak hleak hboundLeak
  refine ⟨shellLabels, leakLabels, shellAnchors, shellRecords, leakAnchors, leakRecords, ?_⟩
  intro j r t hr ht hrt hbranch
  rcases hbranch with hparent | hresidual
  · exact Or.inl hparent
  · right
    have hsub : Icc r t ⊆ Icc a b := Icc_subset_Icc hr.1 ht.2
    have hs : IntervalIntegrable (shell j) volume r t :=
      ((hshell j).mono hsub).intervalIntegrable_of_Icc hrt.le
    have hl : IntervalIntegrable (leak j) volume r t :=
      ((hleak j).mono hsub).intervalIntegrable_of_Icc hrt.le
    have hsplit := interval_work_sum_split hs hl hresidual
    have hsplit' : frontier / 8 ≤ |∫ q in r..t, shell j q| ∨
        frontier / 8 ≤ |∫ q in r..t, leak j q| := by
      simpa only [div_div, show (4 : ℝ) * 2 = 8 by norm_num] using hsplit
    rcases hsplit' with hshellWork | hleakWork
    · left
      have hcharge : frontier / 16 + 2 * (frontier / 128) < |∫ q in r..t, shell j q| := by linarith
      obtain ⟨i, s, hs, q, hq, hrecord, hsample, hmass⟩ := hsreg j r hr t ht hcharge
      refine ⟨i, s, hs, q, hq, hrecord, ?_, ?_⟩ <;> linarith
    · right
      have hcharge : frontier / 16 + 2 * (frontier / 128) < |∫ q in r..t, leak j q| := by linarith
      obtain ⟨i, s, hs, q, hq, hrecord, hsample, hmass⟩ := hlreg j r hr t ht hcharge
      refine ⟨i, s, hs, q, hq, hrecord, ?_, ?_⟩ <;> linarith

end NavierStokes
