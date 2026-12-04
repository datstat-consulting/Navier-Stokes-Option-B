import TaggedFamilyWindowResidualEvents
import PeriodicStrictLabelDescent

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A fixed finite residual registry supports strict-label descent whenever
    every unresolved record supplies a charged subwindow with no parent. -/
theorem exists_windowResidual_finite_strict_descent
    {ι : Type*} {a b frontier B : ℝ} (hab : a ≤ b) (hfrontier : 0 < frontier) (hB : 0 ≤ B)
    (parent : ι → ℝ → ℝ → Prop) (shell leak : ι → ℝ → ℝ)
    (hshell : ∀ i, ContinuousOn (shell i) (Icc a b)) (hleak : ∀ i, ContinuousOn (leak i) (Icc a b))
    (hboundShell : ∀ i t, t ∈ Icc a b → ‖shell i t‖ ≤ B)
    (hboundLeak : ∀ i t, t ∈ Icc a b → ‖leak i t‖ ≤ B) :
    ∃ events : Finset (Bool × ι × ℝ × ℝ),
      (∀ j r t, r ∈ Icc a b → t ∈ Icc r b → r < t →
        (parent j r t ∨ frontier / 4 ≤ |∫ q in r..t, shell j q + leak j q|) →
        parent j r t ∨ ∃ e ∈ events, e.2.2.2 ∈ Ioo r t ∧
          ((e.1 = false ∧ frontier / 64 ≤ |∫ q in r..e.2.2.2, shell j q|) ∨
           (e.1 = true ∧ frontier / 64 ≤ |∫ q in r..e.2.2.2, leak j q|))) ∧
      ∀ terminal : (Bool × ι × ℝ × ℝ) → Prop,
        (∀ x ∈ events, ¬ terminal x → ∃ j r,
          r ∈ Icc a b ∧ x.2.2.2 ∈ Icc r b ∧ r < x.2.2.2 ∧
          ¬ parent j r x.2.2.2 ∧
          frontier / 4 ≤ |∫ q in r..x.2.2.2, shell j q + leak j q|) →
        ∀ root ∈ events, ∃ n ≤ events.card,
          StrictLabelReduction (fun x y => y ∈ events ∧ y.2.2.2 < x.2.2.2) terminal n root := by
  obtain ⟨events, hregistry⟩ := exists_tagged_family_window_residual_events
    hab hfrontier hB parent shell leak hshell hleak hboundShell hboundLeak
  refine ⟨events, hregistry, ?_⟩
  intro terminal hprogress root hroot
  apply finite_strictLabel_reduction events (fun x => x.2.2.2) (fun _ => 0)
    (fun x y => y ∈ events ∧ y.2.2.2 < x.2.2.2) terminal
  · intro x y hxy
    exact Or.inl hxy.2
  · intro x hx hnot
    obtain ⟨j, r, hr, ht, hrt, hnoparent, hcharge⟩ := hprogress x hx hnot
    rcases hregistry j r x.2.2.2 hr ht hrt (Or.inr hcharge) with hp | ⟨y, hy, hywindow, _⟩
    · exact (hnoparent hp).elim
    · exact ⟨y, hy, hy, hywindow.2⟩
  · exact hroot

end NavierStokes
