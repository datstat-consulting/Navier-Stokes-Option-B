import PeriodicRecurrentBandExit

/-!
# Saturation of the above-floor work

Each covered residual input crossing activates its recorded trace. A
fresh insertion grows the active subset of the fixed event register.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Register" => Finset FloorTaylorEvent
local notation "PacketPoint" => PacketTorus × WaveVector

/-- The trace of the above-floor queue from its initial active records. -/
def RetainedAboveFloorRegistry.SaturatesFrom
    {T ν r s M charge L : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedAboveFloorRegistry hu r s M charge N)
    {K : Finset ℤ} {E : Finset WaveVector}
    (test : Register → PeriodicRetainedTransitionTest K N E L) (initial : Register) : Prop := by
  classical
  exact
    let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
    let labels := ownershipRegistryInputLabels registry.packets
    let admitted := bandAdmittedLabels labels K D
    let events := registry.admittedEvents K E
    let first (active : Register) (t : ℝ) :=
      |(test active).highInputWork hu M r t| = charge ∧
      (∀ v ∈ Ico r t, |(test active).highInputWork hu M r v| < charge)
    let step (active next : Register) :=
      ∃ stop ∈ Ioc r s, ∃ t ∈ Ioo r stop, first active t ∧
        ∃ e ∈ events, (e.2 = r ∨ e.2 ∈ Ioc r (t - registry.input_gap)) ∧
          e.1.Nonempty ∧ (∀ j ∈ e.1, j ∉ floorTaylorQueueMarks active ∧ (ownershipInputPacketModes j ∩ D).Nonempty) ∧
          next = insert e active
    ∃ history : List Register,
      let final := (initial :: history).getLast (by simp)
      (initial :: history).IsChain step ∧
      (∀ active ∈ initial :: history, active ⊆ events) ∧ history.length ≤ events.card - initial.card ∧
      ((∀ q ∈ Icc r s, |(test final).highInputWork hu M r q| ≤ charge) ∨
        ∃ t ∈ Ioo r s, first final t ∧ EarlierUnadmittedInputEvent labels admitted registry.records
          (fun P => hu.ownershipInputClusterPower P r) D r registry.frontier t)

set_option maxHeartbeats 2300000 in
/-- Run the above-floor stage with the retained test of each active hull.
    Every insertion has an earlier input time and activates a new record. -/
theorem RetainedAboveFloorRegistry.exists_saturated_queue
    {T ν r s M charge L : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedAboveFloorRegistry hu r s M charge N)
    (hcharge : 0 < charge) {K : Finset ℤ} {E : Finset WaveVector}
    (test : Register → PeriodicRetainedTransitionTest K N E L)
    (hretain : ∀ active ⊆ registry.admittedEvents K E,
      (test active).RetainsAboveFloorInputs M registry.deficit (floorTaylorQueueMarks active))
    (initial : Register) (hinit : initial ⊆ registry.admittedEvents K E) : registry.SaturatesFrom test initial := by
  classical
  unfold RetainedAboveFloorRegistry.SaturatesFrom
  intro D labels admitted events first step
  let valid (active : Register) := active ⊆ events
  let terminal (active : Register) :=
    (∀ q ∈ Icc r s, |(test active).highInputWork hu M r q| ≤ charge) ∨
      ∃ t ∈ Ioo r s, first active t ∧ EarlierUnadmittedInputEvent labels admitted registry.records
        (fun P => hu.ownershipInputClusterPower P r) D r registry.frontier t
  have advance (active : Register) (hactive : valid active) :
      terminal active ∨ ∃ next, step active next ∧ valid next ∧ active.card < next.card := by
    by_cases hbad : ∃ q ∈ Icc r s, charge < |(test active).highInputWork hu M r q|
    · obtain ⟨q, hq, hexcess⟩ := hbad
      have hreset : |(test active).highInputWork hu M r r| < charge := by
        simpa only [PeriodicRetainedTransitionTest.highInputWork, intervalIntegral.integral_same, abs_zero] using hcharge
      have hq' : q ∈ Ioc r s := ⟨hq.1.lt_of_ne (fun h => hreset.not_ge (h.symm ▸ hexcess).le), hq.2⟩
      obtain ⟨t, ht, hhit, hfirst, hins | hout⟩ :=
        registry.crossing_inserts_or_exits (test active) active
          (fun j hj => hretain active hactive j (Finset.mem_inter.mp hj).1) hq' hexcess
      · obtain ⟨e, he, hne, hnew, htime, hcard⟩ := hins
        exact Or.inr ⟨insert e active, ⟨q, hq', t, ht, ⟨hhit, hfirst⟩, e, he, htime, hne, hnew, rfl⟩,
          Finset.insert_subset he hactive, hcard⟩
      · exact Or.inl (Or.inr ⟨t, ⟨ht.1, ht.2.trans_le hq.2⟩, ⟨hhit, hfirst⟩, hout⟩)
    · exact Or.inl (Or.inl (fun q hq => le_of_not_gt (fun h => hbad ⟨q, hq, h⟩)))
  obtain ⟨history, hchain, hvalid, hterminal, hlength⟩ :=
    exists_finite_saturation_chain Finset.card events.card valid terminal step
      (fun _ ha => Finset.card_le_card ha) advance initial hinit
  exact ⟨history, hchain, hvalid, hlength, hterminal⟩

set_option maxHeartbeats 2000000 in
/-- A single mask amplitude retains the above-floor inputs in every
    admissible state of the canonical trace hull. -/
theorem RetainedAboveFloorRegistry.exists_canonical_amplitude
    {T ν r s M charge L : ℝ} {N : ℕ} {γ : Type*} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedAboveFloorRegistry hu r s M charge N)
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hL : 0 < L)
    (base : ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint)
    (hΩ : ∀ k ∈ K, ∀ j ∈ base k, (Ω k j).Nonempty) :
    let S := K.image Int.toNat
    let events := registry.admittedEvents K E
    let H := floorTaylorCanonicalHull S L base floorTaylorEventPacketSeed events
    let ρ := periodicDyadicTraceCollar hL (floorTaylorCanonicalTraceSets S L Ω floorTaylorEventPacketSeed)
    ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ active ⊆ events,
      ∀ test : PeriodicRetainedTransitionTest K N E L,
      test.mask = periodicPairedSoftUnionMask K (H active) ρ A L →
      test.RetainsAboveFloorInputs M registry.deficit (floorTaylorQueueMarks active) := by
  classical
  intro S events H ρ
  let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
  let admitted := bandAdmittedLabels (ownershipRegistryInputLabels registry.packets) K D
  have hDE : D ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hD₀ : (0 : WaveVector) ∉ D := fun h => hE₀ (hDE h)
  have hadmit (e : FloorTaylorEvent) (he : e ∈ events) : e.1 ⊆ admitted := by
    rcases Finset.mem_union.mp he with he | he
    · exact (Finset.mem_filter.mp he).2
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  have hρ (active : Register) (k : ℤ) (hk : k ∈ K) (j : γ ⊕ FloorTaylorEvent) (hj : j ∈ H active k) :
      Measurable (ρ k j) := periodicTraceCollar_measurable (periodicDyadicScale_pos k) hL
    (floorTaylorCanonicalTraceSets_nonempty K S L base Ω hΩ floorTaylorEventPacketSeed events active k hk j hj)
  have hcover (active : Register) (ha : active ∈ events.powerset) (j : OwnershipInputPacketIndex)
      (hj : j ∈ floorTaylorQueueMarks active) (n : WaveVector) (hn : n ∈ D ∩ ownershipInputPacketModes j)
      (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ K ∧ (H active k).Nonempty := by
    have ha' := Finset.mem_powerset.mp ha
    refine floorTaylorCanonicalHull_covers_marked_input_bands K L base events active ha' D hD₀ ?_ j hj n hn k hk
    intro i hi m hm k' hk'
    obtain ⟨e, he, hei⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp (hadmit e (ha' he) hei)).2 m hm k' hk'
  obtain ⟨A₀, hA₀, hA⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets events.powerset
    K E D hE₀ hDE H floorTaylorQueueMarks ρ L (fun active _ => hρ active) hcover registry.deficit_pos
  refine ⟨A₀, hA₀, ?_⟩
  intro A ha active hactive test hmask j hj
  have h := hA A ha active (Finset.mem_powerset.mpr hactive) j hj
  simpa only [hmask, D] using h

/-- Use the same canonical hull amplitude for every insertion in the
    above-floor queue. The tests all use the mask of their current hull. -/
theorem RetainedAboveFloorRegistry.exists_saturated_canonical_queue
    {T ν r s M charge L : ℝ} {N : ℕ} {γ : Type*} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedAboveFloorRegistry hu r s M charge N)
    (hcharge : 0 < charge) (K : Finset ℤ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (hL : 0 < L)
    (base : ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint)
    (hΩ : ∀ k ∈ K, ∀ j ∈ base k, (Ω k j).Nonempty) :
    let S := K.image Int.toNat
    let events := registry.admittedEvents K E
    let H := floorTaylorCanonicalHull S L base floorTaylorEventPacketSeed events
    let ρ := periodicDyadicTraceCollar hL (floorTaylorCanonicalTraceSets S L Ω floorTaylorEventPacketSeed)
    ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ test : Register → PeriodicRetainedTransitionTest K N E L,
      (∀ active ⊆ events, (test active).mask = periodicPairedSoftUnionMask K (H active) ρ A L) →
      ∀ initial ⊆ events, registry.SaturatesFrom test initial := by
  intro S events H ρ
  obtain ⟨A₀, hA₀, hretain⟩ := registry.exists_canonical_amplitude K E hE₀ hL base Ω hΩ
  refine ⟨A₀, hA₀, ?_⟩
  intro A ha test hmask initial hinit
  exact registry.exists_saturated_queue hcharge test
    (fun active hactive => hretain A ha active hactive (test active) (hmask active hactive)) initial hinit

end NavierStokes
