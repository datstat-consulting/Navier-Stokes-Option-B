import RegistrySaturation
import PeriodicFloorTaylorRegistry
import PeriodicRecurrentMaskEndpoints
import PeriodicRecurrentTraceCrossing

/-!
# The finite saturation queue for Taylor residuals

The analytic registry fixes the crossing records before the chart tests
or the hull are chosen. Each insertion activates the traces assigned
to its event and grows the marked input set. The static mask keeps its
seed shoulders throughout the queue.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

/-- The moving center and spatial cutoff of a Taylor chart on a regular interval. -/
structure FloorTaylorChart (r s radius : ℝ) where
  center : ℝ → Space
  centerContinuous : ContinuousOn center (Icc r s)
  cutoff : ℝ × Space → ℝ
  cutoffContinuous : ContinuousOn cutoff (Icc r s ×ˢ univ)
  cutoffCompact : ∃ C : Set Space, IsCompact C ∧ ∀ t ∈ Icc r s, ∀ x ∉ C, cutoff (t, x) = 0
  cutoffBound : ∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, |cutoff (t, x)| ≤ 1
  cutoffRadius : ∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, cutoff (t, x) ≠ 0 → ‖x - center t‖ ≤ radius

/-- A stage test on a regular Taylor chart. -/
structure FloorTaylorRegistryCell (r s radius : ℝ) extends FloorTaylorChart r s radius where
  selector : ℕ → ℕ → ℕ → PacketTriple → ℂ
  selectorMeasurable : ∀ k l m, Measurable (selector k l m)
  selectorBound : ∀ k l m z, ‖selector k l m z‖ ≤ 1

/-- A continuous moving center has a cutoff of the prescribed positive radius. -/
noncomputable def FloorTaylorChart.of_center {r s radius : ℝ} (hR : 0 < radius) (center : ℝ → Space)
    (hc : ContinuousOn center (Icc r s)) : FloorTaylorChart r s radius := by
  let χ (z : ℝ × Space) := max 0 (1 - ‖z.2 - center z.1‖ / radius)
  have hsupp (t : ℝ) (x : Space) (hx : χ (t, x) ≠ 0) : ‖x - center t‖ ≤ radius := by
    by_contra! hout
    apply hx
    have hquot : 1 ≤ ‖x - center t‖ / radius := (le_div_iff₀ hR).mpr (by simpa only [one_mul] using hout.le)
    exact max_eq_left (sub_nonpos.mpr hquot)
  refine ⟨center, hc, χ, ?_, ?_, ?_, fun t _ x _ => hsupp t x⟩
  · have hc' : ContinuousOn (fun z : ℝ × Space => center z.1) (Icc r s ×ˢ (univ : Set Space)) :=
      hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have hdist : ContinuousOn (fun z : ℝ × Space => ‖z.2 - center z.1‖ / radius) (Icc r s ×ˢ (univ : Set Space)) :=
      (continuous_snd.continuousOn.sub hc').norm.div_const _
    have hzero : ContinuousOn (fun _ : ℝ × Space => (0 : ℝ)) (Icc r s ×ˢ (univ : Set Space)) := continuousOn_const
    have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    exact hmax.comp_continuousOn (hzero.prodMk (continuousOn_const.sub hdist))
  · obtain ⟨bound, hbound⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨Metric.closedBall 0 (radius + bound), isCompact_closedBall _ _, fun t ht x hx => ?_⟩
    by_contra hχ
    apply hx
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x‖ = ‖(x - center t) + center t‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - center t‖ + ‖center t‖ := norm_add_le _ _
      _ ≤ radius + bound := add_le_add (hsupp t x hχ) (hbound t ht)
  · intro t _ x _
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (div_nonneg (norm_nonneg _) hR.le))

abbrev FloorTaylorEvent := Finset OwnershipInputPacketIndex × ℝ

private noncomputable instance : DecidableEq FloorTaylorEvent := Classical.decEq _

/-- Include the recorded crossing times and the clusters already above
    the frontier at the start of the block. -/
noncomputable def floorTaylorQueueEvents (labels : Finset OwnershipInputPacketIndex) (records : Finset FloorTaylorEvent)
    (r frontier : ℝ) (power : Finset OwnershipInputPacketIndex → ℝ) : Finset FloorTaylorEvent := by
  classical
  exact records ∪ (labels.powerset.filter (fun P => frontier ≤ power P)).image (fun P => (P, r))

/-- All input labels of the active events remain marked. -/
noncomputable def floorTaylorQueueMarks (active : Finset FloorTaylorEvent) : Finset OwnershipInputPacketIndex := by
  classical
  exact active.biUnion Prod.fst

/-- Activate the prescribed traces of the events in the register, in
    addition to the seed traces. -/
noncomputable def floorTaylorQueueHull {γ : Type*}
    (base : ℤ → Finset γ) (traces : FloorTaylorEvent → ℤ → Finset γ)
    (events active : Finset FloorTaylorEvent) (k : ℤ) : Finset γ := by
  classical
  exact base k ∪ (active ∩ events).biUnion (fun e => traces e k)

private theorem floorTaylorQueueHull_seed_subset {γ : Type*}
    (base : ℤ → Finset γ) (traces : FloorTaylorEvent → ℤ → Finset γ)
    (events active : Finset FloorTaylorEvent) (k : ℤ) :
    base k ⊆ floorTaylorQueueHull base traces events active k := by
  classical
  exact Finset.subset_union_left

theorem floorTaylorQueueHull_mono {γ : Type*}
    (base : ℤ → Finset γ) (traces : FloorTaylorEvent → ℤ → Finset γ)
    (events : Finset FloorTaylorEvent) {active active' : Finset FloorTaylorEvent}
    (h : active ⊆ active') (k : ℤ) :
    floorTaylorQueueHull base traces events active k ⊆ floorTaylorQueueHull base traces events active' k := by
  classical
  intro j hj
  rcases Finset.mem_union.mp hj with hb | ha
  · exact Finset.mem_union_left _ hb
  · obtain ⟨e, he, hj'⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨he₁, he₂⟩ := Finset.mem_inter.mp he
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_inter.mpr ⟨h he₁, he₂⟩, hj'⟩)

theorem floorTaylorQueueHull_retains_event {γ : Type*}
    (base : ℤ → Finset γ) (traces : FloorTaylorEvent → ℤ → Finset γ)
    (events active : Finset FloorTaylorEvent) {e : FloorTaylorEvent} (he : e ∈ events) (ha : e ∈ active) (k : ℤ) :
    traces e k ⊆ floorTaylorQueueHull base traces events active k := by
  classical
  intro j hj
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_inter.mpr ⟨ha, he⟩, hj⟩)

private theorem floorTaylorQueueHull_subset_universe {γ : Type*}
    (base : ℤ → Finset γ) (traces : FloorTaylorEvent → ℤ → Finset γ)
    (events active : Finset FloorTaylorEvent) (k : ℤ) :
    floorTaylorQueueHull base traces events active k ⊆ floorTaylorQueueHull base traces events events k := by
  classical
  intro j hj
  rcases Finset.mem_union.mp hj with hseed | htrace
  · exact Finset.mem_union_left _ hseed
  · obtain ⟨e, he, hj'⟩ := Finset.mem_biUnion.mp htrace
    have he' := (Finset.mem_inter.mp he).2
    exact floorTaylorQueueHull_retains_event base traces events events he' he' k hj'

/-- Count reflected collars in the full event universe. This bound can
    be fixed before any charge tests on the active register. -/
theorem floorTaylorQueueHull_card_le {γ : Type*} (K : Finset ℤ)
    (base : ℤ → Finset γ) (traces : FloorTaylorEvent → ℤ → Finset γ) (events : Finset FloorTaylorEvent) :
    ∀ (active : Finset FloorTaylorEvent) (k : ℤ), k ∈ K →
      ((floorTaylorQueueHull base traces events active k).product (Finset.univ : Finset Bool)).card ≤
        K.sup (fun l => ((floorTaylorQueueHull base traces events events l).product (Finset.univ : Finset Bool)).card) := by
  intro active k hk
  have h := floorTaylorQueueHull_subset_universe base traces events active k
  exact (Finset.card_le_card (Finset.product_subset_product h (fun _ hx => hx))).trans
    (Finset.le_sup (f := fun l =>
      ((floorTaylorQueueHull base traces events events l).product (Finset.univ : Finset Bool)).card) hk)

/-- Every point on an inserted trace that is covered on the adjacent
    slices stays in the core as more events are activated. -/
theorem floorTaylorQueueHull_traceCore_mono {γ : Type*} (K : Finset ℤ)
    (base : ℤ → Finset γ) (traces : FloorTaylorEvent → ℤ → Finset γ) (events : Finset FloorTaylorEvent)
    (Ω : ℤ → γ → Set PacketPoint) {active active' : Finset FloorTaylorEvent} (h : active ⊆ active')
    (radius : ℝ) :
    periodicTraceCore K (floorTaylorQueueHull base traces events active) Ω radius ⊆
      periodicTraceCore K (floorTaylorQueueHull base traces events active') Ω radius := by
  intro z hz
  refine mem_periodicTraceCore.mpr (fun k h₁ h₂ => ?_)
  obtain ⟨hk, j, hj, b, hd⟩ := mem_periodicTraceCore.mp hz k h₁ h₂
  exact ⟨hk, j, floorTaylorQueueHull_mono base traces events h k hj, b, hd⟩

private theorem floorTaylorQueueMarks_subset {labels : Finset OwnershipInputPacketIndex}
    (active : Finset FloorTaylorEvent) (h : ∀ e ∈ active, e.1 ⊆ labels) :
    floorTaylorQueueMarks active ⊆ labels := by
  classical
  intro j hj
  obtain ⟨e, he, hj'⟩ := Finset.mem_biUnion.mp hj
  exact h e he hj'

private theorem floorTaylorQueueMarks_card_lt (active : Finset FloorTaylorEvent)
    (cluster : Finset OwnershipInputPacketIndex) (t : ℝ) (hne : cluster.Nonempty)
    (hnew : ∀ j ∈ cluster, j ∉ floorTaylorQueueMarks active) :
    (floorTaylorQueueMarks active).card < (floorTaylorQueueMarks (insert (cluster, t) active)).card := by
  classical
  unfold floorTaylorQueueMarks
  rw [Finset.biUnion_insert]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, ?_⟩
  obtain ⟨j, hj⟩ := hne
  intro h
  have hmem : j ∈ (cluster, t).1 ∪ active.biUnion Prod.fst := Finset.mem_union_left _ hj
  rw [← h] at hmem
  exact hnew j hj hmem

/-- A queue step keeps the first above-tolerance Taylor crossing and the
    earlier input event (or the input already above its frontier at reset)
    that is inserted because of it. -/
def floorTaylorQueueStep {ι : Type*} (r s M : ℝ) (cells : Finset ι) (τ : ι → ℝ)
    (events : Finset FloorTaylorEvent) (run : Finset FloorTaylorEvent → ι → ℝ → ℝ)
    (active next : Finset FloorTaylorEvent) : Prop :=
  ∃ i ∈ cells, ∃ stop ∈ Ioc r s, τ i < |run active i stop| ∧
    ∃ q ∈ Ioo r stop, |run active i q| = τ i ∧ (∀ t ∈ Ico r q, |run active i t| < τ i) ∧
      ∃ e ∈ events, e.1.Nonempty ∧ (∀ j ∈ e.1,
        j ∉ floorTaylorQueueMarks active ∧ (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty) ∧
        (e.2 = r ∨ e.2 ∈ Ioo r q) ∧ next = insert e active

private theorem queue_chain_subset_final {α : Type*} (step : Finset α → Finset α → Prop)
    (hstep : ∀ a b, step a b → a ⊆ b) (initial : Finset α) (history : List (Finset α))
    (hchain : (initial :: history).IsChain step) :
    ∀ active ∈ initial :: history, active ⊆ (initial :: history).getLast (by simp) := by
  induction history generalizing initial with
  | nil =>
    intro active ha
    obtain rfl : active = initial := List.mem_singleton.mp ha
    exact fun _ h => h
  | cons next rest ih =>
    obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.mp hchain
    intro active ha
    rw [List.getLast_cons_cons]
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact (hstep _ _ h₁).trans (ih next h₂ next (by simp))
    · exact ih next h₂ active hrest

set_option maxHeartbeats 2300000 in
/-- The Taylor queue inserts the prescribed traces of strict input
    events until every Taylor cell passes its tolerance at every endpoint.
    One amplitude preserves the terminal detector and the reset bound
    throughout the history. -/
theorem SolvesOn.exists_saturated_floorTaylorQueue
    {ι γ : Type*} {T ν r s minimumCharge M radius scale detector reset : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hmin : 0 < minimumCharge) (hM : 1 ≤ M) (N : ℕ)
    (hscale : 0 < scale) (hdetector : 0 < detector)
    (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D) (hD : ∀ n ∈ D, 4 * M ≤ frequencyMagnitude n)
    (hcharge : detector ≤ scale * ∑ n ∈ D, velocityModeEnergy (fun x => u (x, s)) n)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r)) M ≤ reset) :
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Finset FloorTaylorEvent, records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        let events := floorTaylorQueueEvents labels records r frontier (fun P => hu.ownershipInputClusterPower P r)
        ∃ cover : Finset ℤ, (∀ k ∈ cover, M ≤ periodicDyadicScale k) ∧
          (∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ cover) ∧
          ∀ (K : Finset ℤ), cover ⊆ K → (∀ k ∈ K, M ≤ periodicDyadicScale k) →
          ∀ (S : Finset ℕ), (∀ k ∈ S, k ≤ N) →
          ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E), D ⊆ E →
          (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
          ∀ (base : ℤ → Finset γ), (∀ k ∈ cover, (base k).Nonempty) →
          ∀ (traces : FloorTaylorEvent → ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint),
          (∀ k ∈ K, ∀ j ∈ floorTaylorQueueHull base traces events events k, (Ω k j).Nonempty) →
          ∀ (L : ℝ) (hL : 0 < L),
          let H := floorTaylorQueueHull base traces events
          let ρ := periodicDyadicTraceCollar hL Ω
          ∃ A₀ : ℝ, ∃ hA₀ : 0 ≤ A₀, ∀ (A : ℝ) (hAA : A₀ ≤ A),
          let hA := hA₀.trans hAA
          let a (active : Finset FloorTaylorEvent) := periodicPairedSoftUnionMask K (H active) ρ A L
          ∃ ha : ∀ active, Measurable (a active),
          let ha₁ (active : Finset FloorTaylorEvent) :=
            periodicPairedSoftUnionMask_abs_le_one K (H active) ρ (L := L) hA
          let energy (active : Finset FloorTaylorEvent) (t : ℝ) :=
            let f (i : Fin 3) := periodicModeSynthesis E (fun n => velocityFourierCoeff (fun x => u (x, t)) n i)
            scale * ∑ i : Fin 3, (⟪periodicDyadicAmbientAntiWick (a active) (ha active) (ha₁ active) (f i), f i⟫_ℂ).re
          (∀ active, energy active r ≤ reset ∧ detector / 4 ≤ energy active s) ∧
          ∀ (cells : Finset ι) (τ : ι → ℝ), (∀ i ∈ cells, minimumCharge ≤ τ i) →
          ∀ (test : Finset FloorTaylorEvent → ι → FloorTaylorRegistryCell r s radius),
          let F := normalizedFourierSourceAt hu zero_lt_one 0
          let run (active : Finset FloorTaylorEvent) (i : ι) (q : ℝ) :=
            let c := test active i
            let G (t : ℝ) := periodicFloorTaylorSourceTest M S N E hE₀ (a active) (ha active) (ha₁ active)
              c.selector (velocityFourierCoeff (fun x => u (x, t))) (c.center t) (fun x => c.cutoff (t, x))
            periodicFloorTaylorRunningWork M S N E hE₀ (a active) (ha active) (ha₁ active)
              c.selector u c.center c.cutoff r q -
              ownershipMarkedPacketWork r q (ownershipMarkedInputPairs J (floorTaylorQueueMarks active)) G F
          ∀ initial : Finset FloorTaylorEvent, initial ⊆ events →
            ∃ history : List (Finset FloorTaylorEvent),
              let final := (initial :: history).getLast (by simp)
              (initial :: history).IsChain (floorTaylorQueueStep r s M cells τ events run) ∧
              (∀ active ∈ initial :: history, active ⊆ events) ∧
              (∀ active ∈ initial :: history, active ⊆ final) ∧
              history.length ≤ labels.card - (floorTaylorQueueMarks initial).card ∧
              (∀ i ∈ cells, ∀ q ∈ Icc r s, |run final i q| ≤ τ i) ∧
              (∀ q ∈ Icc r s, scale * (∑ i ∈ cells, |run final i q|) ≤ scale * (∑ i ∈ cells, τ i)) ∧
              (∀ active ∈ initial :: history, ∀ e ∈ active, ∀ k, traces e k ⊆ H active k) ∧
              (∀ inner outer : ℝ, inner < outer →
                MeasurableSet (periodicTraceCore K (H final) Ω inner) ∧
                MeasurableSet (periodicTraceExterior K (H final) Ω outer) ∧
                Disjoint (periodicTraceCore K (H final) Ω inner) (periodicTraceExterior K (H final) Ω outer)) := by
  classical
  obtain ⟨frontier, hfrontier, J, records, hcard, hrec, hfind⟩ :=
    hu.exists_floorTaylor_unmarked_input_crossing_registry (R := radius) hν hr hrs hs hmin (zero_le_one.trans hM) N
  let labels := ownershipRegistryInputLabels J
  let events := floorTaylorQueueEvents labels records r frontier (fun P => hu.ownershipInputClusterPower P r)
  have hlabels (e : FloorTaylorEvent) (he : e ∈ events) : e.1 ⊆ labels := by
    rcases Finset.mem_union.mp he with hrec' | hreset'
    · exact (hrec e hrec').1
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hreset'
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  have hslice := hu.smoothPeriodicSolenoidal_slice ⟨hr.trans hrs.le, hs⟩
  have hslice₀ := hu.smoothPeriodicSolenoidal_slice ⟨hr, hrs.trans hs⟩
  obtain ⟨cover, hcoverM, hcoverD, hretain⟩ :=
    exists_pairedSoftUnion_retains_terminal_fourier_support hslice.1.continuous hslice.2.1
      D hD₀ hscale hdetector hD hcharge
  refine ⟨frontier, hfrontier, J, records, hcard, hrec, cover, hcoverM, hcoverD, ?_⟩
  intro K hcover hKM S hS E hE₀ hDE hKE base hbase traces Ω hΩ L hL H ρ
  have hH (active : Finset FloorTaylorEvent) (k : ℤ) (hk : k ∈ K) (j : γ) (hj : j ∈ H active k) :
      (Ω k j).Nonempty :=
    hΩ k hk j (floorTaylorQueueHull_subset_universe base traces events active k hj)
  have hρ (active : Finset FloorTaylorEvent) (k : ℤ) (hk : k ∈ K) (j : γ) (hj : j ∈ H active k) :
      Measurable (ρ k j) :=
    periodicTraceCollar_measurable (periodicDyadicScale_pos k) hL (hH active k hk j hj)
  have hseed (k : ℤ) (hk : k ∈ cover) (j : γ) (hj : j ∈ base k) : Measurable (ρ k j) :=
    hρ ∅ k (hcover hk) j (floorTaylorQueueHull_seed_subset base traces events ∅ k hj)
  obtain ⟨A₀, hA₀, hterminal⟩ := hretain base ρ L hseed hbase
  refine ⟨A₀, hA₀, ?_⟩
  intro A hAA hA
  have ha (active : Finset FloorTaylorEvent) : Measurable (periodicPairedSoftUnionMask K (H active) ρ A L) :=
    periodicPairedSoftUnionMask_measurable K (H active) ρ A L (hρ active)
  refine ⟨ha, ?_⟩
  let a (active : Finset FloorTaylorEvent) := periodicPairedSoftUnionMask K (H active) ρ A L
  intro ha₁ energy
  refine ⟨?_, ?_⟩
  · intro active
    have ha₀ (z : Phase) : 0 ≤ a active z :=
      (periodicPairedSoftUnionMask_bounds K (H active) ρ (L := L) hA z).1
    have haK (k : ℤ) (hk : k ∉ K) (z : PacketPoint) : a active (k, z) = 0 := by
      simp only [a, periodicPairedSoftUnionMask, periodicSoftUnionMask, if_neg hk]
    exact ⟨(mul_le_mul_of_nonneg_left
      (sum_periodicDyadicAmbientAntiWick_le_highVelocityEnergy_of_floor hslice₀.1.continuous hslice₀.2.1
        M E hE₀ K hKM (a active) (ha active) ha₀ (ha₁ active) haK) hscale.le).trans hreset,
      hterminal K hcover (H active) (fun k _ => floorTaylorQueueHull_seed_subset base traces events active k)
        (hρ active) A hAA E hDE hE₀⟩
  · intro cells τ hτ test F run initial hinit
    let valid (active : Finset FloorTaylorEvent) := active ⊆ events
    let terminal (active : Finset FloorTaylorEvent) := ∀ i ∈ cells, ∀ q ∈ Icc r s, |run active i q| ≤ τ i
    let step := floorTaylorQueueStep r s M cells τ events run
    have hbound (active : Finset FloorTaylorEvent) (hactive : valid active) :
        (floorTaylorQueueMarks active).card ≤ labels.card :=
      Finset.card_le_card (floorTaylorQueueMarks_subset active (fun _ he => hlabels _ (hactive he)))
    have hadvance (active : Finset FloorTaylorEvent) (hactive : valid active) :
        terminal active ∨ ∃ next, step active next ∧ valid next ∧
          (floorTaylorQueueMarks active).card < (floorTaylorQueueMarks next).card := by
      by_cases hbad : ∃ i ∈ cells, ∃ stop ∈ Icc r s, τ i < |run active i stop|
      · obtain ⟨i, hi, stop, hstop, hlarge⟩ := hbad
        have hresetRun : run active i r = 0 := by
          simp only [run, periodicFloorTaylorRunningWork, ownershipMarkedPacketWork, intervalIntegral.integral_same, sub_zero]
        have hstop' : stop ∈ Ioc r s := ⟨lt_of_le_of_ne hstop.1 (fun he => by
          rw [← he, hresetRun, abs_zero] at hlarge
          exact (hmin.trans_le (hτ i hi)).not_gt hlarge), hstop.2⟩
        have haK (k : ℤ) (hk : k ∉ K) (z : PacketPoint) : a active (k, z) = 0 := by
          simp only [a, periodicPairedSoftUnionMask, periodicSoftUnionMask, if_neg hk]
        let c := test active i
        obtain ⟨q, hq, hhit, hearly, P, hP, hne, hnew, hrec'⟩ :=
          hfind K S E hE₀ hKE hS (a active) (ha active) (ha₁ active) haK c.selector
            c.selectorMeasurable c.selectorBound c.center c.centerContinuous c.cutoff c.cutoffContinuous
            c.cutoffCompact c.cutoffBound c.cutoffRadius (floorTaylorQueueMarks active) hstop' (hτ i hi) hlarge
        obtain ⟨t, ht, htime⟩ : ∃ t : ℝ, (P, t) ∈ events ∧ (t = r ∨ t ∈ Ioo r q) := by
          rcases hrec' with hresetP | ⟨t, ht, ht'⟩
          · exact ⟨r, Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, hresetP⟩, rfl⟩), Or.inl rfl⟩
          · exact ⟨t, Finset.mem_union_left _ ht', Or.inr ht⟩
        refine Or.inr ⟨insert (P, t) active, ?_, Finset.insert_subset ht hactive,
          floorTaylorQueueMarks_card_lt active P t hne (fun j hj => (hnew j hj).1)⟩
        exact ⟨i, hi, stop, hstop', hlarge, q, hq, hhit, hearly, (P, t), ht, hne, hnew, htime, rfl⟩
      · exact Or.inl (fun i hi q hq => le_of_not_gt (fun h => hbad ⟨i, hi, q, hq, h⟩))
    obtain ⟨history, hchain, hvalid, hpass, hlength⟩ :=
      exists_finite_saturation_chain (fun active => (floorTaylorQueueMarks active).card) labels.card valid terminal step
        hbound hadvance initial hinit
    let final := (initial :: history).getLast (by simp)
    have hstep (active next : Finset FloorTaylorEvent) (h : step active next) : active ⊆ next := by
      obtain ⟨i, hi, stop, hstop, hlarge, q, hq, hhit, hearly, e, he, hne, hnew, htime, rfl⟩ := h
      exact Finset.subset_insert _ _
    refine ⟨history, hchain, hvalid, queue_chain_subset_final step hstep initial history hchain, hlength, hpass, ?_, ?_, ?_⟩
    · intro q hq
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => hpass i hi q hq) hscale.le
    · intro active hactive e he k
      exact floorTaylorQueueHull_retains_event base traces events active (hvalid active hactive he) he k
    · intro inner outer hio
      exact ⟨measurableSet_periodicTraceCore (hH final) inner, measurableSet_periodicTraceExterior (hH final) outer,
        disjoint_periodicTraceCore_exterior K (H final) Ω hio⟩

end NavierStokes
