import FamilyParentOrRegisteredResidual

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- The shell and leakage records can be flattened into one preselected
    finite event set, and every residual hit is strictly before its terminal. -/
theorem exists_tagged_family_parent_or_residual_events
    {ι : Type*} {a b frontier B : ℝ} (hab : a < b) (hfrontier : 0 < frontier) (hB : 0 ≤ B)
    (parent : ι → ℝ → Prop) (shell leak : ι → ℝ → ℝ)
    (hshell : ∀ i, ContinuousOn (shell i) (Icc a b)) (hleak : ∀ i, ContinuousOn (leak i) (Icc a b))
    (hboundShell : ∀ i t, t ∈ Icc a b → ‖shell i t‖ ≤ B)
    (hboundLeak : ∀ i t, t ∈ Icc a b → ‖leak i t‖ ≤ B) :
    ∃ events : Finset (Bool × ι × ℝ × ℝ),
      ∀ j r, r ∈ Ioo a b →
        (parent j r ∨ frontier / 4 ≤ |∫ t in r..b, shell j t + leak j t|) →
        parent j r ∨ ∃ e ∈ events, e.2.2.2 ∈ Ioo r b ∧
          ((e.1 = false ∧ frontier / 64 ≤ |∫ t in r..e.2.2.2, shell j t|) ∨
           (e.1 = true ∧ frontier / 64 ≤ |∫ t in r..e.2.2.2, leak j t|)) := by
  classical
  obtain ⟨SL, LL, SA, SR, LA, LR, hreg⟩ :=
    exists_family_registries_for_parent_or_combined_residual hab hfrontier hB parent shell leak
      hshell hleak hboundShell hboundLeak
  let SE : Finset (Bool × ι × ℝ × ℝ) := (Finset.univ : Finset SL).biUnion fun i =>
    (SR i).image fun q => (false, i.1, q.1, q.2)
  let LE : Finset (Bool × ι × ℝ × ℝ) := (Finset.univ : Finset LL).biUnion fun i =>
    (LR i).image fun q => (true, i.1, q.1, q.2)
  refine ⟨SE ∪ LE, ?_⟩
  intro j r hr hbranch
  rcases hreg j r hr hbranch with hp | hs | hl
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
