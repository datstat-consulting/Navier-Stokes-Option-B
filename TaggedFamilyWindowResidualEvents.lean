import FamilyWindowParentOrRegisteredResidual

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A single finite tagged event set covers all tests and subwindows;
    every residual record is strictly before that window's terminal. -/
theorem exists_tagged_family_window_residual_events
    {ι : Type*} {a b frontier B : ℝ} (hab : a ≤ b) (hfrontier : 0 < frontier) (hB : 0 ≤ B)
    (parent : ι → ℝ → ℝ → Prop) (shell leak : ι → ℝ → ℝ)
    (hshell : ∀ i, ContinuousOn (shell i) (Icc a b)) (hleak : ∀ i, ContinuousOn (leak i) (Icc a b))
    (hboundShell : ∀ i t, t ∈ Icc a b → ‖shell i t‖ ≤ B)
    (hboundLeak : ∀ i t, t ∈ Icc a b → ‖leak i t‖ ≤ B) :
    ∃ events : Finset (Bool × ι × ℝ × ℝ),
      ∀ j r t, r ∈ Icc a b → t ∈ Icc r b → r < t →
        (parent j r t ∨ frontier / 4 ≤ |∫ q in r..t, shell j q + leak j q|) →
        parent j r t ∨ ∃ e ∈ events, e.2.2.2 ∈ Ioo r t ∧
          ((e.1 = false ∧ frontier / 64 ≤ |∫ q in r..e.2.2.2, shell j q|) ∨
           (e.1 = true ∧ frontier / 64 ≤ |∫ q in r..e.2.2.2, leak j q|)) := by
  classical
  obtain ⟨SL, LL, SA, SR, LA, LR, hreg⟩ :=
    exists_family_registries_for_window_parent_or_residual hab hfrontier hB parent shell leak
      hshell hleak hboundShell hboundLeak
  let SE : Finset (Bool × ι × ℝ × ℝ) := (Finset.univ : Finset SL).biUnion fun i =>
    (SR i).image fun q => (false, i.1, q.1, q.2)
  let LE : Finset (Bool × ι × ℝ × ℝ) := (Finset.univ : Finset LL).biUnion fun i =>
    (LR i).image fun q => (true, i.1, q.1, q.2)
  refine ⟨SE ∪ LE, ?_⟩
  intro j r t hr ht hrt hbranch
  rcases hreg j r t hr ht hrt hbranch with hp | hs | hl
  · exact Or.inl hp
  · obtain ⟨i, s, _, q, hq, hrec, hmass⟩ := hs
    right
    refine ⟨(false, i.1, s, q), ?_, hq, Or.inl ⟨rfl, hmass⟩⟩
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨(s, q), hrec, rfl⟩⟩
  · obtain ⟨i, s, _, q, hq, hrec, hmass⟩ := hl
    right
    refine ⟨(true, i.1, s, q), ?_, hq, Or.inr ⟨rfl, hmass⟩⟩
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨(s, q), hrec, rfl⟩⟩

end NavierStokes
