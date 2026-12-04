import PeriodicRecurrentRegeneratedRetest

open Filter MeasureTheory Set
open scoped InnerProductSpace

set_option maxHeartbeats 3000000

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector)

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
variable {N : ℕ}
variable (ret : RegeneratedRetest regs basePoint)

/-- A finite chart-work registry at a cutoff chosen independently of the
    receiver hull. -/
structure FlexibleFloorWorkRegistries (hu : SolvesOn (before T) ν u₀ u p)
    (r s M radius τ : ℝ) (N : ℕ) where
  taylor : RetainedFloorTaylorRegistry hu r s M radius τ N
  chart : RetainedFloorChartRegistry hu r s M radius τ N

variable {M radius τ : ℝ}

noncomputable def FlexibleFloorWorkRegistries.events
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N) : Register :=
  queue.chart.events ∪ queue.taylor.events

/-- Only records whose inputs actually meet the low-frequency cutoff can
    be selected by a Taylor or chart crossing. -/
noncomputable def FlexibleFloorWorkRegistries.contactEvents
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N) : Register := by
  classical
  exact queue.events.filter fun x => ∀ j ∈ x.1, (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty

theorem FlexibleFloorWorkRegistries.contactEvents_frequency_le
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
    {x : FloorTaylorEvent} (hx : x ∈ queue.contactEvents) {n : WaveVector}
    (hn : n ∈ ownershipInputClusterModes x.1) : frequencyMagnitude n ≤ 4 * M := by
  obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
  exact ownershipInputPacket_frequency_le_of_cutoff_overlap ((Finset.mem_filter.mp hx).2 j hj) hnj

noncomputable def FlexibleFloorWorkRegistries.work
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
    (chart : FloorTaylorChart r s radius) {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (active : Register)
    (part : Option FloorChartContribution) (q : ℝ) : ℝ :=
  match part with
  | none => test.floorTaylorUnmarkedWork (M := M) hu chart queue.taylor.packets (floorTaylorQueueMarks active) q
  | some part => test.floorChartUnmarkedWork hu part M chart.center chart.cutoff queue.chart.packets
      (floorTaylorQueueMarks active) r q

/-- Both registries are fixed before the chart, mask, or active set. -/
theorem exists_flexibleFloorWorkRegistries (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    {M radius τ : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ radius) (hτ : 0 < τ) (N : ℕ) :
    Nonempty (FlexibleFloorWorkRegistries hu r s M radius τ N) := by
  obtain ⟨taylor⟩ := hu.exists_retainedTransition_floorTaylor_registry hν hr hrs hs hτ hM N
  obtain ⟨chart⟩ := hu.exists_retainedFloorChartRegistry hν hr hrs hs hM hR hτ N
  exact ⟨⟨taylor, chart⟩⟩


/-- A retained transition test built from the receiver hull, including its
    additional fixed event universe. The active set controls the current mask. -/
noncomputable def receiverCellTestAt (N : ℕ) (extra active : Register) (A : ℝ) (hA : 0 ≤ A)
    (S : Finset ℕ) (hS : S ⊆ Finset.range N) (i : CellLabel) :
    PeriodicRetainedTransitionTest ret.shells N (ret.receiverSignedSection N) ret.width := by
  classical
  let st := ret.receiverSignedStage extra active A hA N S hS
  let cell := periodicTransitionCell ret.width st.core st.exterior st.coreMeasurable st.exteriorMeasurable i
  refine { shells := st.shells
           shellsBelow := st.shellsBelow
           shellsCovered := st.shellsCovered
           sectionCovered := fun k hk => ((ret.band_subset_localizedModes k hk).trans Finset.subset_union_left).trans Finset.subset_union_left
           zeroNotMem := ret.zero_notMem_receiverSignedSection _
           mask := st.mask
           maskMeasurable := st.maskMeasurable
           maskBound := st.maskBound
           maskNonneg := fun z => (periodicPairedSoftUnionMask_bounds ret.shells (ret.receiverHull extra active) ret.receiverCollar (L := ret.width) hA z).1
           maskSupported := st.maskSupported
           core := st.core
           exterior := st.exterior
           coreMeasurable := st.coreMeasurable
           exteriorMeasurable := st.exteriorMeasurable
           second := i.1
           selector := fun a b c => (cell a b c).indicator (fun _ => 1)
           selectorMeasurable := fun a b c => measurable_const.indicator
             (measurableSet_periodicTransitionCell ret.width st.core st.exterior st.coreMeasurable st.exteriorMeasurable i a b c)
           selectorBound := fun a b c z => by rw [Set.indicator_apply]; split <;> simp
           selectorSupported := ?_ }
  intro a b c z hz
  have hmem : z ∈ cell a b c := by
    by_contra hnot
    exact hz (Set.indicator_of_notMem hnot _)
  exact hmem.1


variable {ret}

/-- Each step tests the newly enlarged hull, then inserts an earlier record
    selected by the first crossing of its signed Taylor or chart work. -/
def FlexibleFloorWorkRegistries.ReceiverInserts (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
    (ret : RegeneratedRetest regs basePoint) (chart : FloorTaylorChart r s radius) (A : ℝ) (hA : 0 ≤ A)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range N)
    (q : ℝ) (active next : Register) : Prop :=
  ∃ j ∈ periodicTransitionLabels ret.width N, ∃ part : Option FloorChartContribution, ∃ t ∈ Ioo r q,
    let test := ret.receiverCellTestAt N queue.contactEvents active A hA (S active) (hS active) j
    |queue.work chart test active part t| = τ ∧
      (∀ v ∈ Ico r t, |queue.work chart test active part v| < τ) ∧
      ∃ x ∈ queue.contactEvents, x ∉ active ∧ x.1.Nonempty ∧
        (∀ k ∈ x.1, k ∉ floorTaylorQueueMarks active ∧
          (ownershipInputPacketModes k ∩ annularCutoffModes M).Nonempty) ∧
        (x.2 = r ∨ x.2 ∈ Ioo r t) ∧ next = insert x active

/-- An inserted event supplies its complete incident traces on the retained
    shell slices of the enlarged receiver hull. -/
theorem FlexibleFloorWorkRegistries.ReceiverInserts.incident_traces
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N} {chart : FloorTaylorChart r s radius}
    {A : ℝ} {hA : 0 ≤ A} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range N}
    {q : ℝ} {active next : Register} (h : queue.ReceiverInserts ret chart A hA S hS q active next) :
    ∃ t ∈ Ioo r q, ∃ x ∈ queue.contactEvents, x ∉ active ∧ x.2 ∈ Ico r t ∧ next = insert x active ∧
      ∀ {a b c : ℕ}, (a : ℤ) ∈ ret.shells → (b : ℤ) ∈ ret.shells → (c : ℤ) ∈ ret.shells →
      ∀ {x₁ x₂ x₃ : PacketPoint}, x₃ ∈ floorTaylorEventPacketSeed x c →
        periodicDyadicConvectionPhaseDistance a b c x₁ x₂ x₃ < ret.width →
        let onTrace (d : ℕ) (w : PacketPoint) := ∀ k : ℤ, (d : ℤ) ≤ k + 1 → k ≤ (d : ℤ) + 1 →
          w ∈ ret.receiverTraces k (Sum.inr x) ∧ Sum.inr x ∈ ret.receiverHull queue.contactEvents next k
        onTrace a x₁ ∧ onTrace b x₂ ∧ onTrace c x₃ := by
  classical
  obtain ⟨j, hj, part, t, ht, hhit, hfirst, x, hx, hfresh, hne, hcontact, hwhen, rfl⟩ := h
  refine ⟨t, ht, x, hx, hfresh, ?_, rfl, ?_⟩
  · rcases hwhen with hreset | hprior
    · exact ⟨hreset.ge, by simpa only [hreset] using ht.1⟩
    · exact ⟨hprior.1.le, hprior.2⟩
  · intro a b c ha hb hc x₁ x₂ x₃ hz hnear
    exact ret.receiverHull_incident_traces hx (Finset.mem_insert_self _ _) ha hb hc hz hnear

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

/-- Saturate the work while rebuilding the receiver mask after every insertion.
    The event universe and tolerance are fixed before the history begins. -/
theorem FlexibleFloorWorkRegistries.exists_receiver_saturation
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N) (chart : FloorTaylorChart r s radius)
    (A : ℝ) (hA : 0 ≤ A) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range N)
    (initial : Register) (hinit : initial ⊆ ret.events ∪ queue.contactEvents)
    {q : ℝ} (hq : q ∈ Ioc r s) (hτ : 0 < τ) :
    ∃ history : List Register,
      let final := (initial :: history).getLast (by simp)
      (initial :: history).IsChain (queue.ReceiverInserts ret chart A hA S hS q) ∧
      (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ initial ∪ queue.contactEvents ∧
        active ⊆ ret.events ∪ queue.contactEvents) ∧
      (∀ active ∈ initial :: history, active ⊆ final) ∧
      history.length ≤ (initial ∪ queue.contactEvents).card - initial.card ∧
      ∀ j ∈ periodicTransitionLabels ret.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
        |queue.work chart (ret.receiverCellTestAt N queue.contactEvents final A hA (S final) (hS final) j) final part t| ≤ τ := by
  classical
  let all := initial ∪ queue.contactEvents
  let valid (active : Register) := initial ⊆ active ∧ active ⊆ all
  let done (active : Register) := ∀ j ∈ periodicTransitionLabels ret.width N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
    |queue.work chart (ret.receiverCellTestAt N queue.contactEvents active A hA (S active) (hS active) j) active part t| ≤ τ
  let step := queue.ReceiverInserts ret chart A hA S hS q
  have hreset (active : Register) (j : CellLabel) (part : Option FloorChartContribution) :
      queue.work chart (ret.receiverCellTestAt N queue.contactEvents active A hA (S active) (hS active) j) active part r = 0 := by
    cases part <;> simp [FlexibleFloorWorkRegistries.work, PeriodicRetainedTransitionTest.floorTaylorUnmarkedWork,
      PeriodicRetainedTransitionTest.floorTaylorUnmarkedIntervalWork, periodicFloorTaylorRunningWork,
      PeriodicRetainedTransitionTest.floorTaylorMarkedWork, ownershipMarkedPacketWork]
  have advance (active : Register) (ha : valid active) :
      done active ∨ ∃ next, step active next ∧ valid next ∧ active.card < next.card := by
    by_cases hd : done active
    · exact Or.inl hd
    dsimp only [done] at hd
    push Not at hd
    obtain ⟨j, hj, part, a, haI, hbad⟩ := hd
    let test := ret.receiverCellTestAt N queue.contactEvents active A hA (S active) (hS active) j
    have hra : r < a := haI.1.lt_of_ne (fun heq => by
      change τ < |queue.work chart test active part a| at hbad
      rw [← heq, hreset, abs_zero] at hbad
      exact hτ.not_gt hbad)
    have has : a ∈ Ioc r s := ⟨hra, haI.2.trans hq.2⟩
    have hcross : ∃ t ∈ Ioo r a, |queue.work chart test active part t| = τ ∧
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
    obtain ⟨t, ht, hhit, hfirst, x, hx, hfresh, hne, hcontact, hwhen⟩ := hcross
    refine Or.inr ⟨insert x active, ?_, ?_, Finset.card_lt_card (Finset.ssubset_insert hfresh)⟩
    · exact ⟨j, hj, part, t, ⟨ht.1, ht.2.trans_le haI.2⟩, hhit, hfirst, x, hx, hfresh, hne, hcontact, hwhen, rfl⟩
    · exact ⟨ha.1.trans (Finset.subset_insert _ _), Finset.insert_subset (Finset.mem_union_right _ hx) ha.2⟩
  obtain ⟨history, hchain, hvalid, hdone, hlength⟩ := exists_finite_saturation_chain Finset.card all.card
    valid done step (fun _ h => Finset.card_le_card h.2) advance initial ⟨Subset.rfl, Finset.subset_union_left⟩
  have hmono : (initial :: history).IsChain (· ⊆ ·) := by
    apply hchain.imp
    intro active next hstep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnext⟩ := hstep
    rw [hnext]
    exact Finset.subset_insert _ _
  have hretained := chain_subsets_getLast hmono (by simp)
  have hvalid' : ∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ initial ∪ queue.contactEvents ∧
      active ⊆ ret.events ∪ queue.contactEvents := by
    intro active ha
    obtain ⟨hfirst, hbound⟩ := hvalid active ha
    exact ⟨hfirst, hbound, hbound.trans (Finset.union_subset hinit Finset.subset_union_right)⟩
  exact ⟨history, hchain, hvalid', hretained, hlength, hdone⟩

/-- Recombine the saturated work on the enlarged receiver section. -/
theorem FlexibleFloorWorkRegistries.receiver_abs_floorLowLowWork_sub_marked_le
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N) (chart : FloorTaylorChart r s radius)
    (test : PeriodicRetainedTransitionTest ret.shells N (ret.receiverSignedSection N) ret.width)
    (marked : Register) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ M)
    {q : ℝ} (hq : q ∈ Icc r s) (hwork : ∀ part, |queue.work chart test marked part q| ≤ τ) :
    let marks := floorTaylorQueueMarks marked
    let spent (J : Finset OwnershipSpatialSourceIndex) := test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marks r q
    |test.floorLowLowWork hu M r q - test.floorLowLowMarkedWork hu M queue.chart.packets marks r q| ≤
      (3 * τ + |spent queue.taylor.packets|) + |spent queue.chart.packets| := by
  intro marks spent
  obtain ⟨_, hsplit⟩ := hu.floorLowLow_running_eq_affine_add_taylor_add_exterior hν hr
    (hq.1.trans hq.2) hs M hM test.shells N (ret.receiverSignedSection N) test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector test.selectorMeasurable test.selectorBound
    chart.center chart.centerContinuous chart.cutoff chart.cutoffContinuous
  rw [test.floorLowLowMarkedWork_eq_chartSum hu chart queue.chart.packets marks hr le_rfl hq.1 hq.2 hs]
  let remainder := queue.work chart test marked none q + queue.work chart test marked (some .affine) q +
    queue.work chart test marked (some .exterior) q
  have heq : test.floorLowLowWork hu M r q -
        (test.floorChartMarkedWork hu .affine M chart.center chart.cutoff queue.chart.packets marks r q +
          spent queue.chart.packets +
          test.floorChartMarkedWork hu .exterior M chart.center chart.cutoff queue.chart.packets marks r q) =
      (remainder + spent queue.taylor.packets) - spent queue.chart.packets := by
    have hworkSplit : test.floorLowLowWork hu M r q =
        test.floorChartWork .affine M u chart.center chart.cutoff r q +
          periodicFloorTaylorRunningWork M test.shells N (ret.receiverSignedSection N) test.zeroNotMem
            test.mask test.maskMeasurable test.maskBound test.selector u chart.center chart.cutoff r q +
          test.floorChartWork .exterior M u chart.center chart.cutoff r q := hsplit q hq
    rw [hworkSplit]
    dsimp only [remainder, FlexibleFloorWorkRegistries.work, spent, marks, PeriodicRetainedTransitionTest.floorChartUnmarkedWork,
      PeriodicRetainedTransitionTest.floorTaylorUnmarkedWork, PeriodicRetainedTransitionTest.floorTaylorUnmarkedIntervalWork]
    ring
  rw [heq]
  have hrem : |remainder| ≤ 3 * τ :=
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hwork none) (hwork (some .affine))))
      (hwork (some .exterior)))).trans_eq (by ring)
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add hrem le_rfl)) le_rfl


end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes

