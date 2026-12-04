import ContinuousResidualFirstHit

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- Uniformly approximate every restarted increment of a continuous scalar
    primitive using a finite set of starting times fixed in advance. -/
theorem exists_finite_restart_amplitude_net {a b ε : ℝ} (hε : 0 < ε)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :
    ∃ anchors : Finset ℝ, (∀ s ∈ anchors, s ∈ Icc a b) ∧
      ∀ r ∈ Icc a b, ∃ s ∈ anchors, ∀ t : ℝ,
        abs (|f t - f r| - |f t - f s|) < ε := by
  classical
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨S, hS, hSfinite, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded (isCompact_Icc : IsCompact (Icc a b)).totallyBounded δ hδ
  refine ⟨hSfinite.toFinset, ?_, ?_⟩
  · intro s hs
    exact hS (hSfinite.mem_toFinset.mp hs)
  · intro r hr
    obtain ⟨s, hs, hrs⟩ := mem_iUnion₂.mp (hcover hr)
    have hnear : |f r - f s| < ε := by
      simpa only [Real.dist_eq] using hclose r hr s (hS hs) (by simpa only [Metric.mem_ball] using hrs)
    refine ⟨s, hSfinite.mem_toFinset.mpr hs, ?_⟩
    intro t
    calc
      _ ≤ |(f t - f r) - (f t - f s)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |-(f r - f s)| := by congr 1 <;> ring
      _ = |f r - f s| := abs_neg _
      _ < ε := hnear

end NavierStokes
