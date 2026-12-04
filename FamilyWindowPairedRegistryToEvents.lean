import FamilyWindowPairedParentResidual

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- Flatten preselected shell and leakage window registries into one finite
    tagged event set without changing their retained charges. -/
theorem exists_paired_tagged_events_of_window_family_registries
    {ι : Type*} {a b frontier : ℝ} (parent : ι → ℝ → ℝ → Prop)
    (shell leak : ι → ℝ → ℝ) (SL LL : Finset ι)
    (SA : SL → Finset ℝ) (SR : SL → Finset (ℝ × ℝ))
    (LA : LL → Finset ℝ) (LR : LL → Finset (ℝ × ℝ))
    (hreg : ∀ j r t, r ∈ Icc a b → t ∈ Icc r b → r < t →
      (parent j r t ∨ frontier / 4 ≤ |∫ q in r..t, shell j q + leak j q|) →
      parent j r t ∨
        (∃ i : SL, ∃ s ∈ SA i, ∃ q ∈ Ioo r t, (s, q) ∈ SR i ∧
          (frontier / 64 ≤ |∫ v in r..q, shell i v|) ∧
          frontier / 64 ≤ |∫ v in r..q, shell j v|) ∨
        (∃ i : LL, ∃ s ∈ LA i, ∃ q ∈ Ioo r t, (s, q) ∈ LR i ∧
          (frontier / 64 ≤ |∫ v in r..q, leak i v|) ∧
          frontier / 64 ≤ |∫ v in r..q, leak j v|)) :
    ∃ events : Finset (Bool × ι × ℝ × ℝ),
      ∀ j r t, r ∈ Icc a b → t ∈ Icc r b → r < t →
        (parent j r t ∨ frontier / 4 ≤ |∫ q in r..t, shell j q + leak j q|) →
        parent j r t ∨ ∃ e ∈ events, e.2.2.2 ∈ Ioo r t ∧
          ((e.1 = false ∧ frontier / 64 ≤ |∫ q in r..e.2.2.2, shell e.2.1 q| ∧
            frontier / 64 ≤ |∫ q in r..e.2.2.2, shell j q|) ∨
           (e.1 = true ∧ frontier / 64 ≤ |∫ q in r..e.2.2.2, leak e.2.1 q| ∧
            frontier / 64 ≤ |∫ q in r..e.2.2.2, leak j q|)) := by
  classical
  let SE : Finset (Bool × ι × ℝ × ℝ) := (Finset.univ : Finset SL).biUnion fun i =>
    (SR i).image fun q => (false, i.1, q.1, q.2)
  let LE : Finset (Bool × ι × ℝ × ℝ) := (Finset.univ : Finset LL).biUnion fun i =>
    (LR i).image fun q => (true, i.1, q.1, q.2)
  refine ⟨SE ∪ LE, ?_⟩
  intro j r t hr ht hrt hbranch
  rcases hreg j r t hr ht hrt hbranch with hp | hs | hl
  · exact Or.inl hp
  · obtain ⟨i, s, _, q, hq, hrec, hsample, hmass⟩ := hs
    right
    refine ⟨(false, i.1, s, q), ?_, hq, Or.inl ⟨rfl, hsample, hmass⟩⟩
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨(s, q), hrec, rfl⟩⟩
  · obtain ⟨i, s, _, q, hq, hrec, hsample, hmass⟩ := hl
    right
    refine ⟨(true, i.1, s, q), ?_, hq, Or.inr ⟨rfl, hsample, hmass⟩⟩
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨(s, q), hrec, rfl⟩⟩

end NavierStokes
