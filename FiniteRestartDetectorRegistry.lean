import FiniteRestartAmplitudeNet
import PeriodicAffineSourceRegistry

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A fixed finite registry detects a strict work increment starting at any
    time in the compact block. The recorded hit retains its charge up to
    twice the chosen restart approximation error. -/
theorem exists_finite_restart_detector_registry {a b ε frontier : ℝ}
    (hε : 0 < ε) (hgap : 2 * ε < frontier)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :
    ∃ anchors : Finset ℝ, ∃ records : Finset (ℝ × ℝ),
      (∀ s ∈ anchors, s ∈ Icc a b) ∧
      (∀ s t, (s, t) ∈ records ↔ s ∈ anchors ∧
        LowerResetUpperHit (fun q => |f q - f s|) a b ε (frontier - ε) t) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc r b, frontier < |f t - f r| →
        ∃ s ∈ anchors, ∃ q ∈ Ioo r t, (s, q) ∈ records ∧
          frontier - 2 * ε ≤ |f q - f r| := by
  classical
  obtain ⟨anchors, hanchors, hnet⟩ := exists_finite_restart_amplitude_net hε f hf
  let g (s t : ℝ) := |f t - f s|
  have hcont (s : ℝ) (_ : s ∈ anchors) : ContinuousOn (g s) (Icc a b) :=
    (hf.sub continuousOn_const).abs
  have hgap' (s : ℝ) (_ : s ∈ anchors) : ε < frontier - ε := by linarith
  let F := finite_lowerResetUpperHit_records anchors g (fun _ => ε) (fun _ => frontier - ε) hcont hgap'
  refine ⟨anchors, F.toFinset, hanchors, fun s t => F.mem_toFinset, ?_⟩
  intro r hr t ht hcharge
  obtain ⟨s, hs, happrox⟩ := hnet r hr
  have hlow : g s r ≤ ε := by
    have h := (abs_lt.mp (happrox r)).1
    simp only [sub_self, abs_zero] at h
    dsimp only [g]
    linarith
  have hhi : frontier - ε < g s t := by
    have h := (abs_lt.mp (happrox t)).2
    dsimp only [g]
    linarith
  have hsub : Icc r t ⊆ Icc a b := Icc_subset_Icc hr.1 ht.2
  obtain ⟨q, hq, hval, hearly⟩ := exists_first_crossing ht.1 ((hcont s hs).mono hsub)
    (hlow.trans_lt (hgap' s hs)) hhi.le
  have hqt : q < t := lt_of_le_of_ne hq.2 (fun heq => hhi.ne (heq ▸ hval.symm))
  have hqrecord : (s, q) ∈ F.toFinset := F.mem_toFinset.mpr
    ⟨hs, ⟨hr.1.trans hq.1.le, hq.2.trans ht.2⟩, hval,
      r, ⟨hr.1, hq.1⟩, hlow, hearly⟩
  refine ⟨s, hs, q, ⟨hq.1, hqt⟩, hqrecord, ?_⟩
  have h := (abs_lt.mp (happrox q)).1
  dsimp only [g] at hval
  linarith

end NavierStokes
