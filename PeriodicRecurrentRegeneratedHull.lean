import PeriodicRecurrentExitSequence

/-!
# Canonical hull for regenerated recurrent inputs

The above-floor and transport detectors draw from one finite event
universe. The auxiliary shells cover the qualifying records from both
families before an active set or mask amplitude is chosen.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Register" => Finset FloorTaylorEvent
local notation "PacketPoint" => PacketTorus × WaveVector

abbrev RecurrentBlockBandExit.HeatStages
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (frontier b payment : ℝ) :=
  ∀ R ∈ e.transportRadii,
    TransportHeatInputRegistry hu (max b r) s R (Real.sqrt (frontier / 2) / R) payment

/-- The heat and strain families of first-hit records for an enlarged recurrent hull. -/
structure RecurrentBlockBandExit.RegeneratedInputRegistries
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (b payment : ℝ) where
  aboveFloor : e.HeatStages e.aboveFloorRegistry.frontier b payment
  transport : e.HeatStages e.transportRegistry.frontier b payment
  strain : Register

section Registries

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment frontier : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}

namespace RecurrentBlockBandExit

/-- The high-input cutoff of the heat-window detector. -/
noncomputable def heatInputFloor (scale : ℝ) : ℝ := (1 / 16 : ℝ) * Real.sqrt scale / 16

theorem heatInputFloor_div_four_le_recurrent_floor (hscale : 1 ≤ scale) :
    heatInputFloor scale / 4 ≤ scale ^ (5 / 9 : ℝ) / 4 := by
  have hroot : Real.sqrt scale ≤ scale ^ (5 / 9 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hscale (by norm_num)
  calc
    _ ≤ Real.sqrt scale / 4 := by dsimp only [heatInputFloor]; linarith [Real.sqrt_nonneg scale]
    _ ≤ _ := div_le_div_of_nonneg_right hroot (by norm_num)

/-- Keep the records that satisfy the high-input cutoff of this stage. -/
noncomputable def HeatStages.highInputEvents (stages : e.HeatStages frontier b payment) : Register := by
  classical
  exact (e.transportRadii.attach.biUnion fun R => (stages R R.property).records).filter fun x =>
    ∀ k ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude k

theorem HeatStages.mem_highInputEvents (stages : e.HeatStages frontier b payment) {x : FloorTaylorEvent}
    {R : ℝ} (hR : R ∈ e.transportRadii) (hx : x ∈ (stages R hR).records)
    (hband : ∀ k ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude k) :
    x ∈ stages.highInputEvents := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨R, hR⟩, Finset.mem_attach _ _, hx⟩, hband⟩

/-- Only strain records above the reset floor and after the ledger enter
    the same spectral hull as the other regenerated packets. -/
noncomputable def RegeneratedInputRegistries.admittedStrain (regs : e.RegeneratedInputRegistries b payment) : Register := by
  classical
  exact regs.strain.filter fun x => x.2 ∈ Ioc (max b r) s ∧
    ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n

noncomputable def RegeneratedInputRegistries.regeneratedEvents (regs : e.RegeneratedInputRegistries b payment) : Register :=
  (regs.aboveFloor.highInputEvents ∪ regs.transport.highInputEvents) ∪ regs.admittedStrain

noncomputable def RegeneratedInputRegistries.events (regs : e.RegeneratedInputRegistries b payment) : Register :=
  e.taylorActive ∪ regs.regeneratedEvents

noncomputable def RegeneratedInputRegistries.addStrain (regs : e.RegeneratedInputRegistries b payment)
    (records : Register) : e.RegeneratedInputRegistries b payment :=
  { regs with strain := regs.strain ∪ records }

theorem RegeneratedInputRegistries.events_subset_addStrain (regs : e.RegeneratedInputRegistries b payment)
    (records : Register) : regs.events ⊆ (regs.addStrain records).events := by
  classical
  apply Finset.union_subset_union Finset.Subset.rfl
  apply Finset.union_subset_union Finset.Subset.rfl
  intro x hx
  obtain ⟨hrecord, ht⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hrecord, ht⟩

theorem RegeneratedInputRegistries.mem_addStrain_events (regs : e.RegeneratedInputRegistries b payment)
    {records : Register} {x : FloorTaylorEvent} (hx : x ∈ records) (ht : x.2 ∈ Ioc (max b r) s)
    (hband : ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n) :
    x ∈ (regs.addStrain records).events := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx, ht, hband⟩))

theorem RegeneratedInputRegistries.event_after_reset (regs : e.RegeneratedInputRegistries b payment)
    {x : FloorTaylorEvent} (hx : x ∈ regs.regeneratedEvents) : x.2 ∈ Ioc (max b r) s := by
  classical
  have htime {frontier' : ℝ} (stages : e.HeatStages frontier' b payment) (hx : x ∈ stages.highInputEvents) :
      x.2 ∈ Ioc (max b r) s := by
    obtain ⟨R, _, hR⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hx).1
    exact ((stages R R.property).records_first x hR).2.1
  rcases Finset.mem_union.mp hx with hheat | hstrain
  · exact (Finset.mem_union.mp hheat).elim (htime regs.aboveFloor) (htime regs.transport)
  · exact (Finset.mem_filter.mp hstrain).2.1

/-- The same cluster and time appear in the assigned registry and in the
    normalized velocity test recovered from its heat window. -/
def HeatStages.HasInputBefore (stages : e.HeatStages frontier b payment) (x : FloorTaylorEvent) (q : ℝ) : Prop :=
  ∃ R : ℝ, ∃ hR : R ∈ e.transportRadii,
    let A := Real.sqrt (frontier / 2) / R
    let cutoff := transportHeatInputCutoff ν R A payment
    let level := transportHeatInputLevel ν (T - max b r) R A payment
    x ∈ (stages R hR).records ∧ x.1.Nonempty ∧ x.2 ∈ Ioo (max b r) q ∧
      HeatInputVelocityParent u (max b r) x.2 cutoff level x.1

theorem HasStagedBandParent.exists_inputBefore {labels : Finset OwnershipInputPacketIndex} {q : ℝ}
    {stages : e.HeatStages frontier b payment} (parent : e.HasStagedBandParent labels frontier b payment q stages) :
    ∃ x ∈ stages.highInputEvents, stages.HasInputBefore x q := by
  obtain ⟨P, hP, hPne, t, ht, R, hR, hRmem, hside, hfloor, hpower,
    v, hsupport, hsol, hunit, hhit, hfirst, hheat, hinput, S, hSne, z, hz, hrecord, hband, hparent⟩ := parent
  exact ⟨(S, z), stages.mem_highInputEvents hRmem hrecord hband,
    R, hRmem, hrecord, hSne, ⟨hz.1, hz.2.trans ht.2⟩, hparent⟩

/-- A running test stays within its tolerance, or has a first hit and
    an earlier record available for its queue step. -/
def WorkWithinToleranceOrEarlierRecord (work : ℝ → ℝ) (r b t tol : ℝ) (earlier : ℝ → Prop) : Prop :=
  (∀ q ∈ Icc r t, |work q| ≤ tol) ∨
    ∃ q ∈ Ioo b t, |work q| = tol ∧ (∀ v ∈ Ico r q, |work v| < tol) ∧ earlier q

/-- Extract the earlier input records from the actual three routes into
    one fixed universe. An admitted raw transport record is already in
    the local hull, while an outside record is available for insertion. -/
theorem exists_regeneratedInputRegistries_of_stagedRoutes
    (above : e.HasStagedAboveFloorRoute b payment) (transport : e.HasStagedTransportRoute b payment) :
    ∃ regs : e.RegeneratedInputRegistries b payment,
      let M := max 0 floor
      let tol := charge / 16 / scale
      let marked := e.transportRegistry.markedHighInputs e.shells e.sectionModes M e.taylorActive
      let transportParent (q : ℝ) := ∃ x ∈ regs.regeneratedEvents,
        regs.transport.HasInputBefore x (q - e.transportRegistry.gap / 2)
      WorkWithinToleranceOrEarlierRecord (e.transition.highInputWork hu M r) r b e.time tol
        (fun q => ∃ x ∈ regs.regeneratedEvents, regs.aboveFloor.HasInputBefore x q) ∧
      WorkWithinToleranceOrEarlierRecord (e.transition.floorTransportResidualWork M u r) r b e.time tol
        (fun q => (∃ x ∈ e.transportRegistry.admittedEvents e.shells e.sectionModes M,
          x.1.Nonempty ∧ x.1 ⊆ floorTaylorQueueMarks e.taylorActive ∧ x.2 ∈ Ioc (max b r) (q - e.transportRegistry.gap)) ∨
          transportParent q) ∧
      WorkWithinToleranceOrEarlierRecord
        (fun q => e.transition.floorTransportUnmarkedWork hu M r q e.transportRegistry.packets marked)
        r b e.time tol transportParent := by
  obtain ⟨aboveStages, habove⟩ := above
  obtain ⟨transportStages, _, hraw, hunmarked⟩ := transport
  let regs : e.RegeneratedInputRegistries b payment := ⟨aboveStages, transportStages, ∅⟩
  have hparent {q : ℝ} (h : e.HasStagedTransportParent b payment q transportStages) :
      ∃ x ∈ regs.regeneratedEvents, regs.transport.HasInputBefore x (q - e.transportRegistry.gap / 2) := by
    obtain ⟨x, hx, hbefore⟩ := h.exists_inputBefore
    exact ⟨x, Finset.mem_union_left _ (Finset.mem_union_right _ hx), hbefore⟩
  refine ⟨regs, habove.imp id ?_, hraw.imp id ?_, hunmarked.imp id ?_⟩
  · rintro ⟨q, hq, hh, hf, h⟩
    obtain ⟨x, hx, hbefore⟩ := h.exists_inputBefore
    exact ⟨q, hq, hh, hf, x, Finset.mem_union_left _ (Finset.mem_union_left _ hx), hbefore⟩
  · rintro ⟨q, hq, hh, hf, h⟩
    exact ⟨q, hq, hh, hf, h.imp id hparent⟩
  · rintro ⟨q, hq, hh, hf, h⟩
    exact ⟨q, hq, hh, hf, hparent h⟩

/-- Keep the original analysis shells and add the center shells of the
    regenerated packet labels. Empty frequency bands add no shell. -/
noncomputable def RegeneratedInputRegistries.analysisShells (regs : e.RegeneratedInputRegistries b payment) : Finset ℕ := by
  classical
  exact e.shells.image Int.toNat ∪ (floorTaylorQueueMarks regs.regeneratedEvents).biUnion fun j =>
    if (ownershipInputPacketModes j).Nonempty then j.1.elim (fun _ => ∅) (fun d => {d.1.toNat}) else ∅

/-- The mask includes the adjoining slices of every retained analysis
    shell, with no further shell expansion during the queue. -/
noncomputable def RegeneratedInputRegistries.shells (regs : e.RegeneratedInputRegistries b payment) : Finset ℤ :=
  e.shells ∪ regs.analysisShells.biUnion (fun k => {(k : ℤ) - 1, (k : ℤ), (k : ℤ) + 1})

theorem RegeneratedInputRegistries.adjacent_mem_shells (regs : e.RegeneratedInputRegistries b payment)
    {k : ℕ} (hk : k ∈ regs.analysisShells) {l : ℤ} (hkl : (k : ℤ) ≤ l + 1) (hlk : l ≤ (k : ℤ) + 1) : l ∈ regs.shells := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem RegeneratedInputRegistries.analysisShell_scale_ge (regs : e.RegeneratedInputRegistries b payment)
    {k : ℕ} (hk : k ∈ regs.analysisShells) :
    min floor (heatInputFloor scale / 4) ≤ periodicDyadicScale (k : ℤ) := by
  classical
  rcases Finset.mem_union.mp hk with hk | hk
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hj₀, hjfloor, _⟩ := (e.shell_range j).mp hj
    exact (min_le_left _ _).trans (by simpa only [Int.toNat_of_nonneg hj₀.le] using hjfloor)
  · obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨x, hx, hjx⟩ := Finset.mem_biUnion.mp hj
    have hband : ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n := by
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact (Finset.mem_filter.mp hx).2
        · exact (Finset.mem_filter.mp hx).2
      · exact (Finset.mem_filter.mp hx).2.2
    by_cases hne : (ownershipInputPacketModes j).Nonempty
    · obtain ⟨n, hn⟩ := hne
      have hsupp : (ownershipInputPacketModes j).Nonempty := ⟨n, hn⟩
      cases hlabel : j.1 with
      | inl d => simp [hlabel] at hk
      | inr d =>
        have hk' : k = d.1.toNat := by simpa only [if_pos hsupp, hlabel, Sum.elim_inr, Finset.mem_singleton] using hk
        have hn' : n ∈ periodicDyadicBandModes d.1 := by
          simpa only [ownershipInputPacketModes, hlabel, Sum.elim_inr] using hn
        have hd : 0 < d.1 := lt_of_not_ge fun h => by
          rw [periodicDyadicBandModes_eq_empty_of_nonpos h] at hn'
          exact Finset.notMem_empty _ hn'
        rw [hk', Int.toNat_of_nonneg hd.le]
        refine (min_le_right _ _).trans ((div_le_iff₀ (by norm_num)).mpr ?_)
        exact (hband n (Finset.mem_biUnion.mpr ⟨j, hjx, hn⟩)).trans
          (by simpa only [mul_comm] using (mem_periodicDyadicBandModes.mp hn').2.le)
    · simp [if_neg hne] at hk

/-- Adding adjacent slices retains a high-frequency floor on the mask. -/
theorem RegeneratedInputRegistries.shell_scale_ge (regs : e.RegeneratedInputRegistries b payment)
    {k : ℤ} (hk : k ∈ regs.shells) : min floor (heatInputFloor scale / 4) / 2 ≤ periodicDyadicScale k := by
  rcases Finset.mem_union.mp hk with hk | hk
  · have hfloor := ((e.shell_range k).mp hk).2.1
    exact (div_le_div_of_nonneg_right ((min_le_left _ _).trans hfloor) (by norm_num)).trans
      (half_le_self (periodicDyadicScale_pos k).le)
  · obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
    have hmin : (j : ℤ) - 1 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega
    have hhalf : periodicDyadicScale ((j : ℤ) - 1) = periodicDyadicScale (j : ℤ) / 2 := by
      simp [periodicDyadicScale, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (div_le_div_of_nonneg_right (regs.analysisShell_scale_ge hj) (by norm_num)).trans
      (hhalf.ge.trans (periodicDyadicScale_mono hmin))

noncomputable def RegeneratedInputRegistries.sectionModes (regs : e.RegeneratedInputRegistries b payment) : Finset WaveVector :=
  e.sectionModes ∪ regs.shells.biUnion periodicDyadicBandModes

theorem RegeneratedInputRegistries.zero_notMem_sectionModes (regs : e.RegeneratedInputRegistries b payment) :
    (0 : WaveVector) ∉ regs.sectionModes := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact e.transition.zeroNotMem h
  · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    exact periodicDyadicBandModes_zero_notMem k hk

theorem RegeneratedInputRegistries.sectionModes_reflect (regs : e.RegeneratedInputRegistries b payment) (n : WaveVector) :
    -n ∈ regs.sectionModes ↔ n ∈ regs.sectionModes := by
  have hband (k : ℤ) : -n ∈ periodicDyadicBandModes k ↔ n ∈ periodicDyadicBandModes k := by
    simp only [mem_periodicDyadicBandModes, frequencyMagnitude_neg]
  simp only [RegeneratedInputRegistries.sectionModes, Finset.mem_union, Finset.mem_biUnion, e.section_reflect n, hband]

noncomputable def RegeneratedInputRegistries.hull {γ : Type*} (regs : e.RegeneratedInputRegistries b payment)
    (base : ℤ → Finset γ) (active : Register) : ℤ → Finset (γ ⊕ FloorTaylorEvent) :=
  floorTaylorCanonicalHull regs.analysisShells e.width base floorTaylorEventPacketSeed regs.events active

def RegeneratedInputRegistries.traces {γ : Type*} (regs : e.RegeneratedInputRegistries b payment)
    (Ω : ℤ → γ → Set PacketPoint) : ℤ → (γ ⊕ FloorTaylorEvent) → Set PacketPoint :=
  floorTaylorCanonicalTraceSets regs.analysisShells e.width Ω floorTaylorEventPacketSeed

private theorem periodicCanonicalTrace_mono_shells {S S' : Finset ℕ} (hS : S ⊆ S')
    (width : ℝ) (seed : ℕ → Set PacketPoint) (k : ℤ) :
    periodicCanonicalTrace S width seed k ⊆ periodicCanonicalTrace S' width seed k := by
  rintro p (⟨c, hc, h₁, h₂, hp⟩ | ⟨a, ha, b, hb, c, hc, x, y, z, hz, hnear, hp⟩)
  · exact Or.inl ⟨c, hS hc, h₁, h₂, hp⟩
  · exact Or.inr ⟨a, hS ha, b, hS hb, c, hS hc, x, y, z, hz, hnear, hp⟩

theorem floorTaylorCanonicalHull_mono {γ : Type*} {S S' : Finset ℕ} (hS : S ⊆ S')
    (width : ℝ) (base : ℤ → Finset γ) {events events' active active' : Register}
    (hevents : events ⊆ events') (hactive : active ⊆ active') (k : ℤ) :
    floorTaylorCanonicalHull S width base floorTaylorEventPacketSeed events active k ⊆
      floorTaylorCanonicalHull S' width base floorTaylorEventPacketSeed events' active' k := by
  classical
  letI : DecidableEq (γ ⊕ FloorTaylorEvent) := Classical.decEq _
  letI : DecidableEq FloorTaylorEvent := Classical.decEq _
  intro tag htag
  change tag ∈ (base k).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (active ∩ events).biUnion (fun x => floorTaylorCanonicalTraceTags S width floorTaylorEventPacketSeed x k) at htag
  change tag ∈ (base k).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (active' ∩ events').biUnion (fun x => floorTaylorCanonicalTraceTags S' width floorTaylorEventPacketSeed x k)
  rcases Finset.mem_union.mp htag with hbase | htrace
  · exact Finset.mem_union_left _ hbase
  · obtain ⟨x, hx, htag⟩ := Finset.mem_biUnion.mp htrace
    have hx' := Finset.mem_inter.mpr ⟨hactive (Finset.mem_inter.mp hx).1, hevents (Finset.mem_inter.mp hx).2⟩
    unfold floorTaylorCanonicalTraceTags at htag
    split_ifs at htag with htrace
    · have htrace' := htrace.mono (periodicCanonicalTrace_mono_shells hS width (floorTaylorEventPacketSeed x) k)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx', by
        simpa only [floorTaylorCanonicalTraceTags, if_pos htrace'] using htag⟩)
    · exact (Finset.notMem_empty _ htag).elim

theorem RegeneratedInputRegistries.hull_mono {γ : Type*} (regs : e.RegeneratedInputRegistries b payment)
    (base : ℤ → Finset γ) {active active' : Register} (h : active ⊆ active') (k : ℤ) :
    regs.hull base active k ⊆ regs.hull base active' k :=
  floorTaylorCanonicalHull_mono Finset.Subset.rfl e.width base Finset.Subset.rfl h k

theorem RegeneratedInputRegistries.original_hull_subset {γ : Type*} (regs : e.RegeneratedInputRegistries b payment)
    (base : ℤ → Finset γ) {active : Register} (hactive : e.taylorActive ⊆ active) (k : ℤ) :
    floorTaylorCanonicalHull (e.shells.image Int.toNat) e.width base floorTaylorEventPacketSeed e.taylorActive e.taylorActive k ⊆
      regs.hull base active k :=
  floorTaylorCanonicalHull_mono Finset.subset_union_left e.width base Finset.subset_union_left hactive k

/-- Each band of an active regenerated parent has the trace of that
    specific record in the common hull. -/
theorem RegeneratedInputRegistries.input_band_has_trace {γ : Type*} (regs : e.RegeneratedInputRegistries b payment)
    (base : ℤ → Finset γ) {active : Register} {x : FloorTaylorEvent} (hx : x ∈ regs.regeneratedEvents) (hactive : x ∈ active)
    {j : OwnershipInputPacketIndex} (hj : j ∈ x.1) {n : WaveVector} (hn : n ∈ ownershipInputPacketModes j)
    {k : ℤ} (hk : n ∈ periodicDyadicBandModes k) :
    k ∈ regs.shells ∧ Sum.inr x ∈ regs.hull base active k := by
  classical
  have hn₀ : n ≠ 0 := fun h => periodicDyadicBandModes_zero_notMem k (h ▸ hk)
  have hcut : (ownershipInputPacketModes j ∩ annularCutoffModes (frequencyMagnitude n)).Nonempty :=
    ⟨n, Finset.mem_inter.mpr ⟨hn, mem_annularCutoffModes.mpr ⟨hn₀, le_rfl⟩⟩⟩
  obtain ⟨d, _, p, hp, hpd, hseed⟩ := floorTaylorEventPacketSeed_of_annular_hit hj hcut
  have hdS : d ∈ regs.analysisShells := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_biUnion.mpr ⟨x, hx, hj⟩, ?_⟩)
    simp only [if_pos (show (ownershipInputPacketModes j).Nonempty from ⟨n, hn⟩), hp, Sum.elim_inr, hpd,
      Int.toNat_natCast, Finset.mem_singleton]
  have hnd : n ∈ periodicDyadicBandModes (d : ℤ) := by
    simpa only [ownershipInputPacketModes, hp, Sum.elim_inr, hpd] using hn
  have hd₁ : (d : ℤ) ≤ k + 1 := by
    by_contra! h
    exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show k + 2 ≤ (d : ℤ) by omega)) hk hnd
  have hd₂ : k ≤ (d : ℤ) + 1 := by
    by_contra! h
    exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show (d : ℤ) + 2 ≤ k by omega)) hnd hk
  have htrace : (periodicCanonicalTrace regs.analysisShells e.width (floorTaylorEventPacketSeed x) k).Nonempty :=
    ⟨_, Or.inl ⟨d, hdS, hd₁, hd₂, hseed⟩⟩
  have htag : (Sum.inr x : γ ⊕ FloorTaylorEvent) ∈
      floorTaylorCanonicalTraceTags regs.analysisShells e.width floorTaylorEventPacketSeed x k := by
    simp only [floorTaylorCanonicalTraceTags, if_pos htrace, Finset.mem_singleton]
  exact ⟨regs.adjacent_mem_shells hdS hd₁ hd₂, floorTaylorQueueHull_retains_event
    (fun l => (base l).map ⟨Sum.inl, Sum.inl_injective⟩)
    (floorTaylorCanonicalTraceTags regs.analysisShells e.width floorTaylorEventPacketSeed)
    regs.events active (Finset.mem_union_right _ hx) hactive k htag⟩

/-- Activate the recorded parent in the fixed event universe. The step
    preserves the old hull and increases the active count exactly when
    the record is fresh. -/
theorem RegeneratedInputRegistries.activate_input {γ : Type*} (regs : e.RegeneratedInputRegistries b payment)
    (base : ℤ → Finset γ) {active : Register} (hactive : active ⊆ regs.events)
    {x : FloorTaylorEvent} (hx : x ∈ regs.regeneratedEvents) :
    insert x active ⊆ regs.events ∧ (x ∉ active → (insert x active).card = active.card + 1) ∧
      (∀ k, regs.hull base active k ⊆ regs.hull base (insert x active) k) ∧
      ∀ j ∈ x.1, ∀ n ∈ ownershipInputPacketModes j, ∀ k, n ∈ periodicDyadicBandModes k →
        k ∈ regs.shells ∧ Sum.inr x ∈ regs.hull base (insert x active) k := by
  classical
  exact ⟨Finset.insert_subset (Finset.mem_union_right _ hx) hactive,
    Finset.card_insert_of_notMem,
    regs.hull_mono base (Finset.subset_insert _ _),
    fun _ hj _ hn _ hk => regs.input_band_has_trace base hx (Finset.mem_insert_self _ _) hj hn hk⟩

/-- The two input projections of each near interaction with the new
    record and the output seed lie in the common core after insertion. -/
theorem RegeneratedInputRegistries.activate_interaction_core {γ : Type*}
    (regs : e.RegeneratedInputRegistries b payment) (base : ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint)
    (active : Register) {record : FloorTaylorEvent} (hrecord : record ∈ regs.regeneratedEvents)
    {j k l : ℕ} (hj : j ∈ regs.analysisShells) (hk : k ∈ regs.analysisShells) (hl : l ∈ regs.analysisShells)
    {x y z : PacketPoint} (hz : z ∈ floorTaylorEventPacketSeed record l)
    (hnear : periodicDyadicConvectionPhaseDistance j k l x y z < e.width) {L : ℝ} (hL : 0 ≤ L) :
    let core := periodicTraceCore regs.shells (regs.hull base (insert record active)) (regs.traces Ω) L
    ((j : ℤ), x) ∈ core ∧ ((k : ℤ), y) ∈ core ∧ ((l : ℤ), z) ∈ core := by
  classical
  exact floorTaylorQueueHull_canonical_interaction_core regs.shells regs.analysisShells e.width base Ω
    floorTaylorEventPacketSeed regs.events (insert record active) (Finset.mem_union_right _ hrecord)
    (Finset.mem_insert_self _ _) (fun _ hd _ h₁ h₂ => regs.adjacent_mem_shells hd h₁ h₂) hj hk hl hz hnear hL

/-- The mask of an active subset uses the fixed shell and trace universe. -/
noncomputable def RegeneratedInputRegistries.mask {γ : Type*} (regs : e.RegeneratedInputRegistries b payment)
    (base : ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint) {L : ℝ} (hL : 0 < L)
    (A : ℝ) (active : Register) : PeriodicFramePhase → ℝ :=
  periodicPairedSoftUnionMask regs.shells (regs.hull base active) (periodicDyadicTraceCollar hL (regs.traces Ω)) A L

noncomputable def RegeneratedInputRegistries.maskEnergy (regs : e.RegeneratedInputRegistries b payment)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (t : ℝ) : ℝ :=
  let f (i : Fin 3) := periodicModeSynthesis regs.sectionModes (fun n => velocityFourierCoeff (fun x => u (x, t)) n i)
  ∑ i : Fin 3, (⟪periodicDyadicAmbientAntiWick a ha ha₁ (f i), f i⟫_ℂ).re

set_option maxHeartbeats 1800000 in
/-- One amplitude works for every reachable regenerated hull. It retains
    the activated inputs and preserves the normalized terminal detector
    in the same padded section. -/
theorem RegeneratedInputRegistries.exists_mask_amplitude {γ : Type*} (regs : e.RegeneratedInputRegistries b payment)
    (base : ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint)
    (hΩ : ∀ k ∈ regs.shells, ∀ j ∈ base k, (Ω k j).Nonempty)
    (hseed : ∀ n ∈ seeds, ∀ k, n ∈ periodicDyadicBandModes k → (base k).Nonempty)
    (hr : 0 ≤ r) (hs : s < T) {L δ τ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hτ : 0 < τ)
    (hterminal : τ ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n) :
    ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ active ⊆ regs.events,
      let a := regs.mask base Ω hL A active
      ∃ ha : Measurable a, ∃ ha₁ : ∀ z, |a z| ≤ 1,
        (∀ j ∈ floorTaylorQueueMarks (active ∩ regs.regeneratedEvents),
          let f := periodicSolenoidalSectionSignal regs.sectionModes regs.zero_notMem_sectionModes
            (ownershipInverseGradientPacket regs.sectionModes j)
          16 * (∑ i : Fin 3, ∫ z, (1 - a z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
            ∂periodicMultiscaleMeasure) ≤ δ ^ 2) ∧
        τ / 4 ≤ scale * regs.maskEnergy a ha ha₁ s := by
  classical
  let H := regs.hull base
  let ρ := periodicDyadicTraceCollar hL (regs.traces Ω)
  let marked (active : Register) := floorTaylorQueueMarks (active ∩ regs.regeneratedEvents)
  have hρ (active : Register) (k : ℤ) (hk : k ∈ regs.shells) (j : γ ⊕ FloorTaylorEvent) (hj : j ∈ H active k) :
      Measurable (ρ k j) :=
    periodicTraceCollar_measurable (periodicDyadicScale_pos k) hL
      (floorTaylorCanonicalTraceSets_nonempty regs.shells regs.analysisShells e.width base Ω hΩ
        floorTaylorEventPacketSeed regs.events active k hk j hj)
  have hcover (active : Register) (_ : active ∈ regs.events.powerset) (j : OwnershipInputPacketIndex)
      (hj : j ∈ marked active) (n : WaveVector) (hn : n ∈ regs.sectionModes ∩ ownershipInputPacketModes j)
      (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ regs.shells ∧ (H active k).Nonempty := by
    obtain ⟨x, hx, hjx⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hk', hxk⟩ := regs.input_band_has_trace base (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
      hjx (Finset.mem_inter.mp hn).2 hk
    exact ⟨hk', Sum.inr x, hxk⟩
  obtain ⟨Ainputs, hAinputs, hinputs⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets
    regs.events.powerset regs.shells regs.sectionModes regs.sectionModes regs.zero_notMem_sectionModes Finset.Subset.rfl
    H marked ρ L (fun active _ => hρ active) hcover hδ
  let Kseed := regs.shells.filter (fun k => (base k).Nonempty)
  have hKseed : Kseed ⊆ regs.shells := Finset.filter_subset _ _
  have hseedCover (n : WaveVector) (hn : n ∈ seeds) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ Kseed :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (e.seed_shells n hn k hk), hseed n hn k hk⟩
  have hseedHull (k : ℤ) (hk : k ∈ Kseed) : (H ∅ k).Nonempty := by
    letI : DecidableEq (γ ⊕ FloorTaylorEvent) := Classical.decEq _
    letI : DecidableEq FloorTaylorEvent := Classical.decEq _
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hk).2
    exact ⟨Sum.inl j, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩)⟩
  have hreg := hu.smoothPeriodicSolenoidal_slice (show s ∈ Ico 0 T from ⟨hr.trans (e.time_mem.1.trans e.time_mem.2).le, hs⟩)
  have hseeds : seeds ⊆ regs.sectionModes := e.seeds_in_section.trans Finset.subset_union_left
  obtain ⟨Aseed, hAseed, hkeep⟩ := exists_pairedSoftUnion_retains_terminal_fourier_support_on_cover
    hreg.1.continuous hreg.2.1 seeds (fun h => regs.zero_notMem_sectionModes (hseeds h))
    (zero_lt_one.trans_le e.scale_ge_one) hτ hterminal Kseed hseedCover (H ∅) ρ L
    (fun k hk j hj => hρ ∅ k (hKseed hk) j hj) hseedHull
  refine ⟨max Ainputs Aseed, hAinputs.trans (le_max_left _ _), ?_⟩
  intro A hA active hactive a
  have hA' := (le_max_right Ainputs Aseed).trans hA
  refine ⟨periodicPairedSoftUnionMask_measurable regs.shells (H active) ρ A L (hρ active),
    periodicPairedSoftUnionMask_abs_le_one regs.shells (H active) ρ (L := L) (hAseed.trans hA'), ?_, ?_⟩
  · exact hinputs A ((le_max_left Ainputs Aseed).trans hA) active (Finset.mem_powerset.mpr hactive)
  · exact hkeep regs.shells hKseed (H active) (fun k _ => regs.hull_mono base (Finset.empty_subset _) k)
      (hρ active) A hA' regs.sectionModes hseeds regs.zero_notMem_sectionModes

/-- Reset energy is bounded uniformly over the active subset and the
    amplitude, at the frequency floor of the enlarged shell set. -/
theorem RegeneratedInputRegistries.maskEnergy_reset_le {γ : Type*} (regs : e.RegeneratedInputRegistries b payment)
    (base : ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint) {L : ℝ} (hL : 0 < L)
    (A : ℝ) (hA : 0 ≤ A) (active : Register) (hr : 0 ≤ r) (hs : s < T)
    (ha : Measurable (regs.mask base Ω hL A active)) (ha₁ : ∀ z, |regs.mask base Ω hL A active z| ≤ 1) :
    regs.maskEnergy (regs.mask base Ω hL A active) ha ha₁ r ≤
      highVelocityEnergy (fun x => u (x, r)) (min floor (heatInputFloor scale / 4) / 2) := by
  let ρ := periodicDyadicTraceCollar hL (regs.traces Ω)
  have hreg := hu.smoothPeriodicSolenoidal_slice (show r ∈ Ico 0 T from ⟨hr, (e.time_mem.1.trans e.time_mem.2).trans hs⟩)
  exact sum_periodicDyadicAmbientAntiWick_le_highVelocityEnergy_of_floor hreg.1.continuous hreg.2.1 _
    regs.sectionModes regs.zero_notMem_sectionModes regs.shells (fun _ hk => regs.shell_scale_ge hk) _ ha
    (fun z => (periodicPairedSoftUnionMask_bounds regs.shells (regs.hull base active) ρ (L := L) hA z).1)
    ha₁ (fun _ hk _ => if_neg hk)

include hu in
private theorem exists_fourth_moment_highVelocityEnergy_bound (hr : r ∈ Ico 0 T) :
    ∃ C ≥ (0 : ℝ), ∀ R > (0 : ℝ), highVelocityEnergy (fun x => u (x, r)) R ≤ C / R ^ 4 := by
  classical
  obtain ⟨C, hC, hgrad⟩ := hu.exists_high_bandGradient_decay_on_prefix hr.2 1
  refine ⟨C, hC, fun R hR => ?_⟩
  let f (x : Space) := u (x, r)
  have hreg := hu.smoothPeriodicSolenoidal_slice hr
  have hsum := (velocityModeEnergy_hasSum hreg.1.continuous hreg.2.1 0).summable
  have htail : Summable (fun n => if R ≤ frequencyMagnitude n then velocityModeEnergy f n else 0) := by
    simpa only [Set.indicator_apply, Set.mem_setOf_eq] using hsum.indicator {n | R ≤ frequencyMagnitude n}
  apply htail.tsum_le_of_sum_le
  intro D
  let selected := D.filter (fun k => R ≤ frequencyMagnitude k)
  have hcut (k : WaveVector) (hk : k ∈ selected) : R ≤ frequencyMagnitude k := (Finset.mem_filter.mp hk).2
  have hG := hgrad r ⟨hr.1, le_rfl⟩ hR selected hcut
  change R ^ 2 * (∑ k ∈ selected, frequencyMagnitude k ^ 2 * velocityModeEnergy f k) ≤ C at hG
  rw [← Finset.sum_filter]
  change (∑ k ∈ selected, velocityModeEnergy f k) ≤ _
  apply (le_div_iff₀ (pow_pos hR 4)).mpr
  calc
    _ = R ^ 2 * ∑ k ∈ selected, R ^ 2 * velocityModeEnergy f k := by rw [← Finset.mul_sum]; ring
    _ ≤ R ^ 2 * ∑ k ∈ selected, frequencyMagnitude k ^ 2 * velocityModeEnergy f k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (hcut k hk) 2) (velocityModeEnergy_nonneg f k)) (sq_nonneg R)
    _ ≤ C := hG

include hu in
/-- The physical reset tail at the common hull floor, independently of
    the stage registries and the masks used to retest them. -/
theorem exists_regeneratedHull_reset_tail (hr : r ∈ Ico 0 T) :
    ∃ C ≥ (0 : ℝ), ∀ {scale floor : ℝ}, 1 ≤ scale → heatInputFloor scale / 4 ≤ floor →
      scale * highVelocityEnergy (fun x => u (x, r)) (min floor (heatInputFloor scale / 4) / 2) ≤ C / scale := by
  obtain ⟨C, hC, htail⟩ := exists_fourth_moment_highVelocityEnergy_bound (hu := hu) hr
  refine ⟨C * 2048 ^ 4, by positivity, ?_⟩
  intro scale floor hscale₁ hfloor
  have hscale := zero_lt_one.trans_le hscale₁
  let R := Real.sqrt scale / 2048
  have hR : 0 < R := by dsimp only [R]; positivity
  have hcutoff : min floor (heatInputFloor scale / 4) / 2 = R := by
    rw [min_eq_right hfloor]
    dsimp only [heatInputFloor, R]
    ring
  have hRpow : R ^ 4 = scale ^ 2 / (2048 : ℝ) ^ 4 := by
    dsimp only [R]
    rw [div_pow, show Real.sqrt scale ^ 4 = (Real.sqrt scale ^ 2) ^ 2 by ring, Real.sq_sqrt hscale.le]
  rw [hcutoff]
  calc
    _ ≤ scale * (C / R ^ 4) := mul_le_mul_of_nonneg_left (htail R hR) hscale.le
    _ = _ := by rw [hRpow]; field_simp [hscale.ne']

/-- At a fixed regular reset, the normalized energy of an enlarged
    recurrent mask is bounded by a constant times the reciprocal scale.
    The constant is common to all regenerated registries and active sets. -/
theorem exists_regeneratedHull_reset_budget (hr : r ∈ Ico 0 T) :
    ∃ C ≥ (0 : ℝ),
      ∀ {s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ} {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      (regs : e.RegeneratedInputRegistries b payment), s < T → heatInputFloor scale / 4 ≤ floor →
      ∀ {γ : Type*} (base : ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint) {L : ℝ} (hL : 0 < L)
        (A : ℝ), 0 ≤ A → ∀ active : Register,
        ∀ ha : Measurable (regs.mask base Ω hL A active),
        ∀ ha₁ : ∀ z, |regs.mask base Ω hL A active z| ≤ 1,
          scale * regs.maskEnergy (regs.mask base Ω hL A active) ha ha₁ r ≤ C / scale := by
  obtain ⟨C, hC, htail⟩ := exists_regeneratedHull_reset_tail (hu := hu) hr
  refine ⟨C, hC, ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs hs hfloor
    γ base Ω L hL A hA active ha ha₁
  exact (mul_le_mul_of_nonneg_left (regs.maskEnergy_reset_le base Ω hL A hA active hr.1 hs ha ha₁)
    (zero_le_one.trans e.scale_ge_one)).trans (htail e.scale_ge_one hfloor)

end RecurrentBlockBandExit
end Registries
end NavierStokes
