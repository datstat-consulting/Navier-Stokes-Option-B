import PeriodicStrictLabelDescent
import PeriodicStrictParentAnnularPayment

open MeasureTheory Set

namespace NavierStokes

/-- A reduction remains valid when its step relation is enlarged. -/
theorem StrictLabelReduction.mono_step {α : Type*} {step₁ step₂ : α → α → Prop}
    {terminal : α → Prop} {n : ℕ} {root : α}
    (h : StrictLabelReduction step₁ terminal n root) (hstep : ∀ x y, step₁ x y → step₂ x y) :
    StrictLabelReduction step₂ terminal n root := by
  induction h with
  | terminal ht => exact .terminal ht
  | next hxy _ ih => exact .next (hstep _ _ hxy) ih

theorem AffineStrictParentAtLevel.mono_hit
    {T ν reset hit later level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {x : FloorTaylorEvent}
    (h : AffineStrictParentAtLevel hu reset hit level x) (hle : hit ≤ later) :
    AffineStrictParentAtLevel hu reset later level x := by
  obtain ⟨hne, ht, hlevel, hcross, hfirst, cutoff, hcutoff, hvelocity⟩ := h
  exact ⟨hne, ⟨ht.1, ht.2.trans_le hle⟩, hlevel, hcross, hfirst, cutoff, hcutoff, hvelocity⟩

/-- A terminal reached through recorded strict parents remains a strict
    parent before the original hit. -/
theorem StrictLabelReduction.affineStrictParent_terminal_with_parent
    {T ν reset hit level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {events : Finset FloorTaylorEvent}
    {terminal : FloorTaylorEvent → Prop} {n : ℕ} {root : FloorTaylorEvent}
    (h : StrictLabelReduction (fun x y => y ∈ events ∧ AffineStrictParentAtLevel hu reset x.2 level y)
      terminal n root) (hroot : root ∈ events) (hparent : AffineStrictParentAtLevel hu reset hit level root) :
    ∃ last ∈ events, terminal last ∧ AffineStrictParentAtLevel hu reset hit level last ∧
      ((n = 0 ∧ last = root) ∨ (0 < n ∧ last.2 < root.2)) := by
  revert hroot hparent
  induction h with
  | terminal ht =>
    intro hroot hparent
    exact ⟨_, hroot, ht, hparent, Or.inl ⟨rfl, rfl⟩⟩
  | @next n x y hxy hrest ih =>
    intro hroot hparent
    have hyparent := hxy.2.mono_hit hparent.2.1.2.le
    obtain ⟨last, hlast, hterminal, hlastParent, htime⟩ := ih hxy.1 hyparent
    refine ⟨last, hlast, hterminal, hlastParent, Or.inr ⟨by omega, ?_⟩⟩
    rcases htime with ⟨_, rfl⟩ | ⟨_, hlt⟩
    · exact hxy.2.2.1.2
    · exact hlt.trans hxy.2.2.1.2

/-- A terminal candidate has a high bounded cluster and enough power for
    the stated annular frontier. -/
def StrictParentAnnularCandidate (lower level δ : ℝ) (x : FloorTaylorEvent) : Prop :=
  ∃ cutoff : ℝ,
    (∀ k ∈ ownershipInputClusterModes x.1, 4 * lower ≤ frequencyMagnitude k) ∧
    (∀ k ∈ ownershipInputClusterModes x.1, frequencyMagnitude k ≤ 4 * cutoff) ∧
    128 * cutoff * δ ^ 2 < level

/-- The fixed-frontier annular candidate condition forces its frontier to
    decrease as the lower frequency bound increases. -/
theorem StrictParentAnnularCandidate.frequency_cost
    {T ν reset hit lower level δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {x : FloorTaylorEvent}
    (hparent : AffineStrictParentAtLevel hu reset hit level x)
    (hcandidate : StrictParentAnnularCandidate lower level δ x) :
    128 * lower * δ ^ 2 < level := by
  obtain ⟨_hne, _ht, hlevel, _hcross, _hfirst, oldCutoff, _hold, hvelocity⟩ := hparent
  have hpower : level ≤ ∑ k ∈ ownershipInputClusterModes x.1,
      frequencyMagnitude k ^ 2 * velocityModeEnergy (fun y => u (y, x.2)) k := hvelocity.2.1
  have hnonempty : (ownershipInputClusterModes x.1).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hpower
    simp only [Finset.sum_empty] at hpower
    linarith
  obtain ⟨k, hk⟩ := hnonempty
  obtain ⟨cutoff, hfloor, hcutoff, hcharge⟩ := hcandidate
  have hle : lower ≤ cutoff := by linarith [hfloor k hk, hcutoff k hk]
  nlinarith [sq_nonneg δ]

/-- A fixed positive frontier cannot satisfy that candidate condition once
    its lower frequency exceeds the corresponding power budget. -/
theorem StrictParentAnnularCandidate.not_of_frequency_cost
    {T ν reset hit lower level δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {x : FloorTaylorEvent}
    (hparent : AffineStrictParentAtLevel hu reset hit level x)
    (hlarge : level ≤ 128 * lower * δ ^ 2) : ¬ StrictParentAnnularCandidate lower level δ x := by
  intro hcandidate
  exact (not_lt_of_ge hlarge) (StrictParentAnnularCandidate.frequency_cost hparent hcandidate)

/-- If every nonterminal recorded parent reduces to another recorded strict
    parent, finite descent reaches an annular candidate and produces its
    paid interval before the original hit. -/
theorem SolvesOn.finite_strictParent_descent_has_paid_annulus
    {T ν reset hit level lower δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hreset : 0 ≤ reset) (hhit : hit < T)
    (hlower : 1 ≤ lower) (hδ : 0 < δ) (base : Space)
    (events : Finset FloorTaylorEvent) (root : FloorTaylorEvent) (hroot : root ∈ events)
    (hrootParent : AffineStrictParentAtLevel hu reset hit level root)
    (hprogress : ∀ x ∈ events, AffineStrictParentAtLevel hu reset hit level x →
      ¬ StrictParentAnnularCandidate lower level δ x →
      ∃ y ∈ events, AffineStrictParentAtLevel hu reset x.2 level y)
    (hsmall : ∀ j : ℤ, lower ≤ periodicDyadicScale j →
      4 * (periodicDyadicScale j * ∑ k ∈ periodicDyadicBandModes j,
        velocityModeEnergy (fun y => u (y, reset)) k) < δ ^ 2) :
    ∃ n ≤ events.card, ∃ last ∈ events, StrictParentAnnularCandidate lower level δ last ∧
      AffineStrictParentAtLevel hu reset hit level last ∧
      StrictLabelReduction (fun x y => y ∈ events ∧ AffineStrictParentAtLevel hu reset x.2 level y)
        (StrictParentAnnularCandidate lower level δ) n root ∧
      ∃ j : ℤ, ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
        reset < w.left ∧ w.right ≤ last.2 ∧ w.right < hit ∧ lower ≤ w.scale ∧
        w.scale = periodicDyadicScale j ∧ δ ^ 2 = w.scale *
          ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun y => u (y, w.right)) k := by
  classical
  let valid := events.filter (fun x => AffineStrictParentAtLevel hu reset hit level x)
  have hrootValid : root ∈ valid := Finset.mem_filter.mpr ⟨hroot, hrootParent⟩
  have hprogressValid : ∀ x ∈ valid, ¬ StrictParentAnnularCandidate lower level δ x →
      ∃ y ∈ valid, AffineStrictParentAtLevel hu reset x.2 level y := by
    intro x hx hnot
    obtain ⟨hxEvents, hxParent⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, hyEvents, hyParent⟩ := hprogress x hxEvents hxParent hnot
    exact ⟨y, Finset.mem_filter.mpr ⟨hyEvents, hyParent.mono_hit hxParent.2.1.2.le⟩, hyParent⟩
  obtain ⟨n, hn, hchain⟩ := finite_affineStrictParent_reduction hu valid
    (StrictParentAnnularCandidate lower level δ) hprogressValid hrootValid
  obtain ⟨last, hlast, hcandidate, hparent, _htime⟩ :=
    hchain.affineStrictParent_terminal_with_parent hrootValid hrootParent
  have hlastEvents : last ∈ events := (Finset.mem_filter.mp hlast).1
  have hnEvents : n ≤ events.card := hn.trans (Finset.card_filter_le _ _)
  have hchainEvents : StrictLabelReduction
      (fun x y => y ∈ events ∧ AffineStrictParentAtLevel hu reset x.2 level y)
      (StrictParentAnnularCandidate lower level δ) n root :=
    hchain.mono_step (fun _ _ h => ⟨(Finset.mem_filter.mp h.1).1, h.2⟩)
  obtain ⟨cutoff, hfloor, hcutoff, hcharge⟩ := hcandidate
  obtain ⟨j, w, hwleft, hwright, hwhit, hwlower, _hwupper, hwscale, hwfrontier⟩ :=
    hu.strictParent_has_paid_annular_interval hν hmean hreset hhit hlower hδ base last hparent
      hfloor hcutoff hcharge hsmall
  exact ⟨n, hnEvents, last, hlastEvents, ⟨cutoff, hfloor, hcutoff, hcharge⟩, hparent, hchainEvents,
    j, w, hwleft, hwright, hwhit, hwlower, hwscale, hwfrontier⟩

end NavierStokes
