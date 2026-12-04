import FiniteRestartWorkRegistry

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- Preselect registries for shell and leakage work. A charge in either
    term on any restarted window selects an earlier recorded hit. -/
theorem exists_pairedResidual_work_registries {a b frontier : ℝ}
    (hab : a ≤ b) (hfrontier : 0 < frontier)
    (shell leak : ℝ → ℝ) (hshell : ContinuousOn shell (Icc a b))
    (hleak : ContinuousOn leak (Icc a b)) :
    ∃ (shellAnchors leakAnchors : Finset ℝ)
      (shellRecords leakRecords : Finset (ℝ × ℝ)),
      ∀ r ∈ Icc a b, ∀ t ∈ Icc r b,
        (frontier / 8 ≤ |∫ τ in r..t, shell τ| →
          ∃ s ∈ shellAnchors, ∃ q ∈ Ioo r t, (s, q) ∈ shellRecords ∧
            frontier / 32 ≤ |∫ τ in r..q, shell τ|) ∧
        (frontier / 8 ≤ |∫ τ in r..t, leak τ| →
          ∃ s ∈ leakAnchors, ∃ q ∈ Ioo r t, (s, q) ∈ leakRecords ∧
            frontier / 32 ≤ |∫ τ in r..q, leak τ|) := by
  have hε : 0 < frontier / 64 := by positivity
  have hgap : 2 * (frontier / 64) < frontier / 16 := by linarith
  obtain ⟨shellAnchors, shellRecords, _, _, hs⟩ :=
    exists_finite_restart_work_registry hab hε hgap shell hshell
  obtain ⟨leakAnchors, leakRecords, _, _, hl⟩ :=
    exists_finite_restart_work_registry hab hε hgap leak hleak
  refine ⟨shellAnchors, leakAnchors, shellRecords, leakRecords, ?_⟩
  intro r hr t ht
  constructor
  · intro hcharge
    have hstrict : frontier / 16 < |∫ τ in r..t, shell τ| := by linarith
    obtain ⟨s, hsA, q, hq, hrec, hmass⟩ := hs r hr t ht hstrict
    refine ⟨s, hsA, q, hq, hrec, ?_⟩
    linarith
  · intro hcharge
    have hstrict : frontier / 16 < |∫ τ in r..t, leak τ| := by linarith
    obtain ⟨s, hsA, q, hq, hrec, hmass⟩ := hl r hr t ht hstrict
    refine ⟨s, hsA, q, hq, hrec, ?_⟩
    linarith

end NavierStokes
