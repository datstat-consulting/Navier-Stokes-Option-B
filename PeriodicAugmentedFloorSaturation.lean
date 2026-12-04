import PeriodicSignedFloorInputSplit
import PeriodicFloorSplitHull

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
variable {ret : RegeneratedRetest regs basePoint} {N : ℕ} {M radius τ : ℝ}

/-- A chart input is resolved when its charged side is either in the low
    field or is an active above-floor side record. -/
def FlexibleFloorWorkSplitRegistry.SideResolved
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (H : ℝ) (active : Register) (x : FloorTaylorEvent) (q : ℝ) : Prop :=
  ∃ P ⊆ x.1, P.Nonempty ∧ ∃ v ∈ Ico r q, (P, v) ∈ split.contactEvents ∧
    (v = r ∨ v ∈ Ioo r x.2) ∧
    (v = r ∨ hu.ownershipInputClusterPower P v = queue.splitLevel ∧
      ∀ z ∈ Ico r v, hu.ownershipInputClusterPower P z < queue.splitLevel) ∧
    (((0 : WaveVector) ∉ ownershipInputClusterModes P ∧
      HeatInputVelocityParent u r v H queue.splitLevel P ∧
      HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (4 * H) (fun y => u (y, z.2)) z.1)
        r v H queue.splitLevel P) ∨
      (∀ n ∈ ownershipInputClusterModes P, H ≤ frequencyMagnitude n) ∧
        HeatInputVelocityParent u r v M queue.splitLevel P ∧ (P, v) ∈ active)

/-- Each step is either a signed chart-work insertion or the insertion of
    a charged above-floor side source of an already active chart record. -/
def FlexibleFloorWorkSplitRegistry.SignedInserts
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (ret : RegeneratedRetest regs basePoint)
    (chart : FloorTaylorChart r s radius) (A : ℝ) (hA : 0 ≤ A)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ)
    (active next : Register) : Prop :=
  ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q ∧
    ((∃ j ∈ periodicTransitionLabels ret.width N, ∃ part : Option FloorChartContribution, ∃ t ∈ Ioo r q,
        let test := ret.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j
        |queue.work chart test active part t| = τ ∧
          (∀ v ∈ Ico r t, |queue.work chart test active part v| < τ) ∧
          ∃ x ∈ queue.contactEvents, x ∉ active ∧ x.1.Nonempty ∧
            (∀ k ∈ x.1, k ∉ floorTaylorQueueMarks active ∧
              (ownershipInputPacketModes k ∩ annularCutoffModes M).Nonempty) ∧
            (x.2 = r ∨ x.2 ∈ Ioo r t) ∧ next = insert x active) ∨
      ∃ x ∈ active, x ∈ queue.contactEvents ∧ x.2 ∈ Ico r q ∧
        ∃ P ⊆ x.1, P.Nonempty ∧ ∃ v ∈ Ico r q, (P, v) ∈ split.contactEvents ∧
          (v = r ∨ v ∈ Ioo r x.2) ∧
          (v = r ∨ hu.ownershipInputClusterPower P v = queue.splitLevel ∧
            ∀ z ∈ Ico r v, hu.ownershipInputClusterPower P z < queue.splitLevel) ∧
          (∀ n ∈ ownershipInputClusterModes P, H ≤ frequencyMagnitude n) ∧
          HeatInputVelocityParent u r v M queue.splitLevel P ∧ (P, v) ∉ active ∧ next = insert (P, v) active)

/-- Both kinds of insertion use a fresh event before the current signed
    hit, with reset events admitted at the left endpoint. -/
theorem FlexibleFloorWorkSplitRegistry.SignedInserts.event_before_hit
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    {split : FlexibleFloorWorkSplitRegistry queue} {chart : FloorTaylorChart r s radius}
    {A : ℝ} {hA : 0 ≤ A} {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range N}
    {cells : Finset CellLabel} {hit : Register → CellLabel → ℝ → Prop} {H : ℝ} {active next : Register}
    (h : split.SignedInserts ret chart A hA S hS cells hit H active next) :
    ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q ∧ ∃ x ∈ split.expandedEvents,
      x ∉ active ∧ x.2 ∈ Ico r q ∧ next = insert x active := by
  classical
  obtain ⟨i, hi, q, hq, hhit, hchart | hside⟩ := h
  · obtain ⟨j, hj, part, t, ht, hwork, hfirst, x, hx, hfresh, hne, hcontact, hwhen, hnext⟩ := hchart
    refine ⟨i, hi, q, hq, hhit, x, Finset.mem_union_left _ hx, hfresh, ?_, hnext⟩
    rcases hwhen with hreset | hprior
    · exact ⟨hreset.ge, by simpa only [hreset] using hq.1⟩
    · exact ⟨hprior.1.le, hprior.2.trans ht.2⟩
  · obtain ⟨x, hx, hxq, hxt, P, hP, hne, v, hv, hevent, htime, hfirst, hband, hparent, hfresh, hnext⟩ := hside
    exact ⟨i, hi, q, hq, hhit, (P, v), Finset.mem_union_right _ hevent, hfresh, hv, hnext⟩

private theorem chain_subsets_getLast {α : Type*} {l : List (Finset α)}
    (h : l.IsChain (· ⊆ ·)) (hne : l ≠ []) :
    ∀ a ∈ l, a ⊆ l.getLast hne := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp h
      intro a ha
      simp only [List.getLast_cons_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hxy.trans (ih hrest (by simp) y (by simp))
      · exact ih hrest (by simp) a ha

set_option maxHeartbeats 5000000 in
/-- Saturate signed chart work and above-floor side sources in one finite
    history, retesting the actual expanded mask after every insertion. -/
theorem FlexibleFloorWorkSplitRegistry.exists_signed_saturation
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (chart : FloorTaylorChart r s radius)
    (A : ℝ) (hA : 0 ≤ A) (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (cells : Finset CellLabel) (hit : Register → CellLabel → ℝ → Prop) (H : ℝ)
    (hr : 0 ≤ r) (hs : s < T) (hH : 0 < H) (hM : 0 < M) (hτ : 0 < τ)
    (hcross : ∀ active ⊆ ret.events ∪ split.expandedEvents,
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q)
    (initial : Register) (hinit : initial ⊆ ret.events ∪ split.expandedEvents) :
    ∃ history : List Register,
      let final := (initial :: history).getLast (by simp)
      (initial :: history).IsChain (split.SignedInserts ret chart A hA S hS cells hit H) ∧
      (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ ret.events ∪ split.expandedEvents) ∧
      (∀ active ∈ initial :: history, active ⊆ final) ∧
      history.length ≤ (ret.events ∪ split.expandedEvents).card - initial.card ∧
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit final i q ∧
        (∀ j ∈ periodicTransitionLabels ret.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
          |queue.work chart (ret.receiverCellTestAt N split.expandedEvents final A hA (S final) (hS final) j)
            final part t| ≤ τ) ∧
        ∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H final x q := by
  classical
  let all := ret.events ∪ split.expandedEvents
  let valid (active : Register) := initial ⊆ active ∧ active ⊆ all
  let workDone (active : Register) (q : ℝ) := ∀ j ∈ periodicTransitionLabels ret.width N,
    ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
      |queue.work chart (ret.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j)
        active part t| ≤ τ
  let sideDone (active : Register) (q : ℝ) :=
    ∀ x ∈ active, x ∈ queue.contactEvents → x.2 ∈ Ico r q → split.SideResolved H active x q
  let done (active : Register) := ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q ∧ workDone active q ∧ sideDone active q
  let step := split.SignedInserts ret chart A hA S hS cells hit H
  have hreset (active : Register) (j : CellLabel) (part : Option FloorChartContribution) :
      queue.work chart (ret.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j) active part r = 0 := by
    cases part <;> simp [FlexibleFloorWorkRegistries.work, PeriodicRetainedTransitionTest.floorTaylorUnmarkedWork,
      PeriodicRetainedTransitionTest.floorTaylorUnmarkedIntervalWork, periodicFloorTaylorRunningWork,
      PeriodicRetainedTransitionTest.floorTaylorMarkedWork, ownershipMarkedPacketWork]
  have advance (active : Register) (ha : valid active) :
      done active ∨ ∃ next, step active next ∧ valid next ∧ active.card < next.card := by
    obtain ⟨i, hi, q, hq, hhit⟩ := hcross active ha.2
    by_cases hw : workDone active q
    · by_cases hd : sideDone active q
      · exact Or.inl ⟨i, hi, q, hq, hhit, hw, hd⟩
      · dsimp only [sideDone] at hd
        push Not at hd
        obtain ⟨x, hxactive, hx, hxt, hnot⟩ := hd
        obtain ⟨P, hP, hne, v, hv, hevent, htime, hfirst, hparent⟩ :=
          split.resolve hr hs hH hM hq.2.le hx hxt
        have hcontact : (P, v) ∈ split.contactEvents := split.contactEvent_of_subset hx hP hevent
        rcases hparent with hlow | ⟨hband, hparent⟩
        · exact (hnot ⟨P, hP, hne, v, hv, hcontact, htime, hfirst, Or.inl hlow⟩).elim
        · by_cases hmem : (P, v) ∈ active
          · exact (hnot ⟨P, hP, hne, v, hv, hcontact, htime, hfirst, Or.inr ⟨hband, hparent, hmem⟩⟩).elim
          · refine Or.inr ⟨insert (P, v) active, ?_, ?_, Finset.card_lt_card (Finset.ssubset_insert hmem)⟩
            · exact ⟨i, hi, q, hq, hhit, Or.inr ⟨x, hxactive, hx, hxt, P, hP, hne, v, hv,
                hcontact, htime, hfirst, hband, hparent, hmem, rfl⟩⟩
            · exact ⟨ha.1.trans (Finset.subset_insert _ _),
                Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_union_right _ hcontact)) ha.2⟩
    · dsimp only [workDone] at hw
      push Not at hw
      obtain ⟨j, hj, part, a, haI, hbad⟩ := hw
      let test := ret.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) j
      have hra : r < a := haI.1.lt_of_ne (fun heq => by
        change τ < |queue.work chart test active part a| at hbad
        rw [← heq, hreset, abs_zero] at hbad
        exact hτ.not_gt hbad)
      have has : a ∈ Ioc r s := ⟨hra, haI.2.trans hq.2.le⟩
      have hfind : ∃ t ∈ Ioo r a, |queue.work chart test active part t| = τ ∧
          (∀ v ∈ Ico r t, |queue.work chart test active part v| < τ) ∧
          ∃ x ∈ queue.contactEvents, x ∉ active ∧ x.1.Nonempty ∧
            (∀ k ∈ x.1, k ∉ floorTaylorQueueMarks active ∧
              (ownershipInputPacketModes k ∩ annularCutoffModes M).Nonempty) ∧
            (x.2 = r ∨ x.2 ∈ Ioo r t) := by
        cases part with
        | none =>
          obtain ⟨t, ht, hhit, hfirst, x, hx, hfresh, hne, hcontact, hwhen⟩ :=
            queue.taylor.crossing_inserts test chart active has hbad
          have hx' : x ∈ queue.contactEvents := Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ hx, fun k hk => (hcontact k hk).2⟩
          exact ⟨t, ht, hhit, hfirst, x, hx', hfresh, hne, hcontact, hwhen⟩
        | some part =>
          obtain ⟨t, ht, hhit, hfirst, x, hx, hfresh, hne, hcontact, hwhen⟩ :=
            queue.chart.crossing_inserts test part chart active has hbad
          have hx' : x ∈ queue.contactEvents := Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ hx, fun k hk => (hcontact k hk).2⟩
          exact ⟨t, ht, hhit, hfirst, x, hx', hfresh, hne, hcontact, hwhen⟩
      obtain ⟨t, ht, hchartHit, hfirst, x, hx, hfresh, hne, hcontact, hwhen⟩ := hfind
      refine Or.inr ⟨insert x active, ?_, ?_, Finset.card_lt_card (Finset.ssubset_insert hfresh)⟩
      · exact ⟨i, hi, q, hq, hhit, Or.inl ⟨j, hj, part, t, ⟨ht.1, ht.2.trans_le haI.2⟩,
          hchartHit, hfirst, x, hx, hfresh, hne, hcontact, hwhen, rfl⟩⟩
      · exact ⟨ha.1.trans (Finset.subset_insert _ _),
          Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_union_left _ hx)) ha.2⟩
  obtain ⟨history, hchain, hvalid, hdone, hlength⟩ := exists_finite_saturation_chain Finset.card all.card
    valid done step (fun _ h => Finset.card_le_card h.2) advance initial ⟨Subset.rfl, hinit⟩
  have hmono : (initial :: history).IsChain (· ⊆ ·) := by
    apply hchain.imp
    intro active next hstep
    obtain ⟨i, hi, q, hq, hhit, hchart | hside⟩ := hstep
    · obtain ⟨_, _, _, _, _, _, _, x, _, _, _, _, _, hnext⟩ := hchart
      rw [hnext]
      exact Finset.subset_insert _ _
    · obtain ⟨x, hx, hxq, hxt, P, hP, hne, v, hv, he, ht, hf, hb, hp, hnew, hnext⟩ := hside
      rw [hnext]
      exact Finset.subset_insert _ _
  exact ⟨history, hchain, hvalid, chain_subsets_getLast hmono (by simp), hlength, hdone⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
