import PeriodicAffineStrictHighParents

open Set

namespace NavierStokes

/-- A strict-label reduction either moves to an earlier event or advances
    the finite registry order at the same event time. -/
def StrictLabelStep {α : Type*} (time : α → ℝ) (stage : α → ℕ) (x y : α) : Prop :=
  time y < time x ∨ (time y = time x ∧ stage x < stage y)

/-- A finite strict-label reduction ending at a declared terminal event. -/
inductive StrictLabelReduction {α : Type*} (step : α → α → Prop) (terminal : α → Prop) :
    ℕ → α → Prop where
  | terminal {x} : terminal x → StrictLabelReduction step terminal 0 x
  | next {n x y} : step x y → StrictLabelReduction step terminal n y →
      StrictLabelReduction step terminal (n + 1) x

private noncomputable def strictLabelRank {α : Type*} (events : Finset α)
    (time : α → ℝ) (stage : α → ℕ) (x : α) : ℕ := by
  classical
  exact (events.filter (fun y => StrictLabelStep time stage x y)).card

private theorem strictLabelStep_trans {α : Type*} {time : α → ℝ} {stage : α → ℕ}
    {x y z : α} (hxy : StrictLabelStep time stage x y) (hyz : StrictLabelStep time stage y z) :
    StrictLabelStep time stage x z := by
  rcases hxy with hxy | ⟨hxy, hstage⟩
  · rcases hyz with hyz | ⟨hyz, _⟩
    · exact Or.inl (hyz.trans hxy)
    · exact Or.inl (by simpa only [hyz] using hxy)
  · rcases hyz with hyz | ⟨hyz, hstage'⟩
    · exact Or.inl (by simpa only [hxy] using hyz)
    · exact Or.inr ⟨hyz.trans hxy, hstage.trans hstage'⟩

private theorem strictLabelRank_decreases {α : Type*} (events : Finset α)
    (time : α → ℝ) (stage : α → ℕ) {x y : α}
    (hy : y ∈ events) (hxy : StrictLabelStep time stage x y) :
    strictLabelRank events time stage y < strictLabelRank events time stage x := by
  classical
  unfold strictLabelRank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro z hz
    obtain ⟨hz, hyz⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz, strictLabelStep_trans hxy hyz⟩
  · intro heq
    have hmem : y ∈ events.filter (fun z => StrictLabelStep time stage x z) :=
      Finset.mem_filter.mpr ⟨hy, hxy⟩
    rw [← heq] at hmem
    have hself := (Finset.mem_filter.mp hmem).2
    rcases hself with h | ⟨_, h⟩ <;> exact (lt_irrefl _ h).elim

/-- On a finite event registry, any progressive strict-label reduction
    reaches a terminal event after at most as many steps as recorded events. -/
theorem finite_strictLabel_reduction {α : Type*} (events : Finset α)
    (time : α → ℝ) (stage : α → ℕ) (step : α → α → Prop) (terminal : α → Prop)
    (hstep : ∀ x y, step x y → StrictLabelStep time stage x y)
    (hprogress : ∀ x ∈ events, ¬ terminal x → ∃ y ∈ events, step x y)
    {root : α} (hroot : root ∈ events) :
    ∃ n ≤ events.card, StrictLabelReduction step terminal n root := by
  classical
  have hrec : ∀ k : ℕ, ∀ x ∈ events, strictLabelRank events time stage x ≤ k →
      ∃ n ≤ k, StrictLabelReduction step terminal n x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx hrank
      by_cases hterm : terminal x
      · exact ⟨0, Nat.zero_le _, .terminal hterm⟩
      · obtain ⟨y, hy, hxy⟩ := hprogress x hx hterm
        have hlt := (strictLabelRank_decreases events time stage hy (hstep x y hxy)).trans_le hrank
        obtain ⟨n, hn, hchain⟩ := ih (strictLabelRank events time stage y) hlt y hy le_rfl
        exact ⟨n + 1, by omega, .next hxy hchain⟩
  have hbound : strictLabelRank events time stage root ≤ events.card := by
    unfold strictLabelRank
    exact Finset.card_filter_le _ _
  exact hrec events.card root hroot hbound

/-- Each strict first-hit parent is earlier than the event it reduces. -/
theorem affineStrictParent_is_strictLabelStep
    {T ν r level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {x y : FloorTaylorEvent}
    (h : AffineStrictParentAtLevel hu r x.2 level y) (stage : FloorTaylorEvent → ℕ) :
    StrictLabelStep Prod.snd stage x y := Or.inl h.2.1.2

/-- If each unresolved recorded event supplies another recorded strict
    first-hit parent, that reduction reaches a terminal event in finitely
    many steps without leaving the preassigned registry. -/
theorem finite_affineStrictParent_reduction
    {T ν r level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (events : Finset FloorTaylorEvent)
    (terminal : FloorTaylorEvent → Prop)
    (hprogress : ∀ x ∈ events, ¬ terminal x →
      ∃ y ∈ events, AffineStrictParentAtLevel hu r x.2 level y)
    {root : FloorTaylorEvent} (hroot : root ∈ events) :
    ∃ n ≤ events.card,
      StrictLabelReduction (fun x y => y ∈ events ∧ AffineStrictParentAtLevel hu r x.2 level y) terminal n root := by
  exact finite_strictLabel_reduction events Prod.snd (fun _ => 0)
    (fun x y => y ∈ events ∧ AffineStrictParentAtLevel hu r x.2 level y) terminal
    (fun _ _ h => affineStrictParent_is_strictLabelStep h.2 (fun _ => 0))
    (fun x hx ht => by
      obtain ⟨y, hy, hparent⟩ := hprogress x hx ht
      exact ⟨y, hy, hy, hparent⟩) hroot

/-- A recorded strict-parent reduction ends at a recorded terminal event.
    Every nonempty reduction ends strictly earlier than its initial event. -/
theorem StrictLabelReduction.affineStrictParent_terminal
    {T ν r level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {events : Finset FloorTaylorEvent}
    {terminal : FloorTaylorEvent → Prop} {n : ℕ} {root : FloorTaylorEvent}
    (h : StrictLabelReduction (fun x y => y ∈ events ∧ AffineStrictParentAtLevel hu r x.2 level y)
      terminal n root) (hroot : root ∈ events) :
    ∃ last ∈ events, terminal last ∧
      ((n = 0 ∧ last = root) ∨ (0 < n ∧ last.2 < root.2)) := by
  revert hroot
  induction h with
  | terminal ht =>
    intro hroot
    exact ⟨_, hroot, ht, Or.inl ⟨rfl, rfl⟩⟩
  | @next n x y hxy hrest ih =>
    intro hroot
    obtain ⟨last, hlast, hterminal, htime⟩ := ih hxy.1
    refine ⟨last, hlast, hterminal, Or.inr ⟨by omega, ?_⟩⟩
    rcases htime with ⟨_, rfl⟩ | ⟨_, hlt⟩
    · exact hxy.2.2.1.2
    · exact hlt.trans hxy.2.2.1.2

/-- Progressive finite strict-parent reduction produces a terminal record
    in the same registry, with its original chronological ordering. -/
theorem finite_affineStrictParent_reaches_terminal
    {T ν r level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (events : Finset FloorTaylorEvent)
    (terminal : FloorTaylorEvent → Prop)
    (hprogress : ∀ x ∈ events, ¬ terminal x →
      ∃ y ∈ events, AffineStrictParentAtLevel hu r x.2 level y)
    {root : FloorTaylorEvent} (hroot : root ∈ events) :
    ∃ n ≤ events.card, ∃ last ∈ events, terminal last ∧
      ((n = 0 ∧ last = root) ∨ (0 < n ∧ last.2 < root.2)) ∧
      StrictLabelReduction (fun x y => y ∈ events ∧ AffineStrictParentAtLevel hu r x.2 level y) terminal n root := by
  obtain ⟨n, hn, hchain⟩ := finite_affineStrictParent_reduction hu events terminal hprogress hroot
  obtain ⟨last, hlast, hterminal, htime⟩ := hchain.affineStrictParent_terminal hroot
  exact ⟨n, hn, last, hlast, hterminal, htime, hchain⟩

end NavierStokes
