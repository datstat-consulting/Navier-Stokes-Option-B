import PeriodicTraceCollar
import PeriodicRecurrentMaskCrossing
import PeriodicFloorMaskRetention

/-!
# Trace regions for the recurrent registry

The core tests the inner distance on each adjacent slice. The exterior
starts beyond the outer collars on all active adjacent slices and both
frequency labels. These regions supply the buffers in the energy estimate
for the same trace profiles used in the reset and terminal tests.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector

private noncomputable def pairedTraceDistance (k : ℤ) (Ω : Set PacketPoint) (b : Bool)
    (z : PacketPoint) : ℝ :=
  periodicPacketTraceDistance (periodicDyadicScale k) Ω (z.1, if b then -z.2 else z.2)

private theorem measurable_pairedTraceDistance (k : ℤ) {Ω : Set PacketPoint} (hΩ : Ω.Nonempty)
    (b : Bool) : Measurable (pairedTraceDistance k Ω b) :=
  (periodicPacketTraceDistance_measurable (periodicDyadicScale_pos k) hΩ).comp
    (measurable_fst.prodMk ((measurable_of_countable
      (fun n : WaveVector => if b then -n else n)).comp measurable_snd))

private def adjacentSlice (k : ℤ) : Set Phase :=
  {z | z.1 ≤ k + 1 ∧ k ≤ z.1 + 1}

private theorem measurableSet_adjacentSlice (k : ℤ) : MeasurableSet (adjacentSlice k) :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_const (measurable_fst.add measurable_const))

/-- On each adjacent slice the core requires an active trace within the
    inner radius, with either frequency label allowed. -/
noncomputable def periodicTraceCore {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (Ω : ℤ → ι → Set PacketPoint) (radius : ℝ) : Set Phase :=
  ⋂ k : ℤ, (adjacentSlice k)ᶜ ∪
    (if k ∈ K then ⋃ j : H k, ⋃ b : Bool, {z | pairedTraceDistance k (Ω k j) b z.2 ≤ radius} else ∅)

/-- The exterior stays outside the outer radius of every reflected trace
    on the adjacent active slices. -/
noncomputable def periodicTraceExterior {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (Ω : ℤ → ι → Set PacketPoint) (radius : ℝ) : Set Phase :=
  ⋂ k : K, (adjacentSlice k)ᶜ ∪
    (⋂ j : H k, ⋂ b : Bool, {z | radius ≤ pairedTraceDistance k (Ω k j) b z.2})

theorem mem_periodicTraceCore {ι : Type*} {K : Finset ℤ} {H : ℤ → Finset ι}
    {Ω : ℤ → ι → Set PacketPoint} {radius : ℝ} {z : Phase} :
    z ∈ periodicTraceCore K H Ω radius ↔
      ∀ k : ℤ, z.1 ≤ k + 1 → k ≤ z.1 + 1 → k ∈ K ∧ ∃ j ∈ H k, ∃ b : Bool,
        periodicPacketTraceDistance (periodicDyadicScale k) (Ω k j)
          (z.2.1, if b then -z.2.2 else z.2.2) ≤ radius := by
  classical
  simp only [periodicTraceCore, mem_iInter, mem_union, mem_compl_iff, adjacentSlice, mem_setOf_eq]
  constructor
  · intro hz k h₁ h₂
    have h := (hz k).resolve_left (fun hn => hn ⟨h₁, h₂⟩)
    by_cases hk : k ∈ K
    · rw [if_pos hk, mem_iUnion] at h
      obtain ⟨j, hj⟩ := h
      obtain ⟨b, hb⟩ := mem_iUnion.mp hj
      exact ⟨hk, j, j.property, b, hb⟩
    · simp [if_neg hk] at h
  · intro hz k
    by_cases h : z.1 ≤ k + 1 ∧ k ≤ z.1 + 1
    · obtain ⟨hk, j, hj, b, hd⟩ := hz k h.1 h.2
      exact Or.inr (by rw [if_pos hk]; exact mem_iUnion.mpr ⟨⟨j, hj⟩, mem_iUnion.mpr ⟨b, hd⟩⟩)
    · exact Or.inl h

theorem mem_periodicTraceExterior {ι : Type*} {K : Finset ℤ} {H : ℤ → Finset ι}
    {Ω : ℤ → ι → Set PacketPoint} {radius : ℝ} {z : Phase} :
    z ∈ periodicTraceExterior K H Ω radius ↔
      ∀ k ∈ K, z.1 ≤ k + 1 → k ≤ z.1 + 1 → ∀ j ∈ H k, ∀ b : Bool,
        radius ≤ periodicPacketTraceDistance (periodicDyadicScale k) (Ω k j)
          (z.2.1, if b then -z.2.2 else z.2.2) := by
  classical
  simp only [periodicTraceExterior, mem_iInter, mem_union, mem_compl_iff, adjacentSlice, mem_setOf_eq]
  constructor
  · intro hz k hk h₁ h₂ j hj b
    exact ((hz ⟨k, hk⟩).resolve_left (fun hn => hn ⟨h₁, h₂⟩)) ⟨j, hj⟩ b
  · intro hz k
    by_cases h : z.1 ≤ k + 1 ∧ k ≤ z.1 + 1
    · exact Or.inr (fun j b => hz k k.property h.1 h.2 j j.property b)
    · exact Or.inl h

theorem measurableSet_periodicTraceCore {ι : Type*} {K : Finset ℤ} {H : ℤ → Finset ι}
    {Ω : ℤ → ι → Set PacketPoint} (hΩ : ∀ k ∈ K, ∀ j ∈ H k, (Ω k j).Nonempty)
    (radius : ℝ) : MeasurableSet (periodicTraceCore K H Ω radius) := by
  apply MeasurableSet.iInter
  intro k
  refine (measurableSet_adjacentSlice k).compl.union ?_
  split_ifs with hk
  · exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun b =>
      measurableSet_le ((measurable_pairedTraceDistance k (hΩ k hk j j.property) b).comp
        measurable_snd) measurable_const
  · exact MeasurableSet.empty

theorem measurableSet_periodicTraceExterior {ι : Type*} {K : Finset ℤ} {H : ℤ → Finset ι}
    {Ω : ℤ → ι → Set PacketPoint} (hΩ : ∀ k ∈ K, ∀ j ∈ H k, (Ω k j).Nonempty)
    (radius : ℝ) : MeasurableSet (periodicTraceExterior K H Ω radius) := by
  apply MeasurableSet.iInter
  intro k
  exact (measurableSet_adjacentSlice k).compl.union
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun b =>
      measurableSet_le measurable_const ((measurable_pairedTraceDistance k
        (hΩ k k.property j j.property) b).comp measurable_snd))

theorem disjoint_periodicTraceCore_exterior {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (Ω : ℤ → ι → Set PacketPoint) {inner outer : ℝ} (hr : inner < outer) :
    Disjoint (periodicTraceCore K H Ω inner) (periodicTraceExterior K H Ω outer) := by
  refine Set.disjoint_left.mpr fun z hz he => ?_
  have hle : z.1 ≤ z.1 + 1 := by omega
  obtain ⟨hk, j, hj, b, hdist⟩ := mem_periodicTraceCore.mp hz z.1 hle hle
  exact (not_le_of_gt hr) ((mem_periodicTraceExterior.mp he z.1 hk hle hle j hj b).trans hdist)

theorem mem_periodicTraceCore_of_trace {ι : Type*} {K : Finset ℤ} {H : ℤ → Finset ι}
    {Ω : ℤ → ι → Set PacketPoint} {radius : ℝ} {z : Phase} (hr : 0 ≤ radius)
    (htrace : ∀ k : ℤ, z.1 ≤ k + 1 → k ≤ z.1 + 1 → k ∈ K ∧ ∃ j ∈ H k, ∃ b : Bool,
      (z.2.1, if b then -z.2.2 else z.2.2) ∈ Ω k j) :
    z ∈ periodicTraceCore K H Ω radius := by
  refine mem_periodicTraceCore.mpr fun k h₁ h₂ => ?_
  obtain ⟨hk, j, hj, b, hz⟩ := htrace k h₁ h₂
  exact ⟨hk, j, hj, b, (periodicPacketTraceDistance_eq_zero_of_mem (periodicDyadicScale_pos k) hz).trans_le hr⟩

/-- The smooth profile attached to a trace in a selected dyadic slice. -/
noncomputable def periodicDyadicTraceCollar {ι : Type*} {L : ℝ} (hL : 0 < L)
    (Ω : ℤ → ι → Set PacketPoint) (k : ℤ) (j : ι) : PacketPoint → ℝ :=
  periodicTraceCollar (periodicDyadicScale k) hL (Ω k j)

theorem periodicDyadicTraceCollar_core_buffer {ι : Type*} {K : Finset ℤ} {H : ℤ → Finset ι}
    {Ω : ℤ → ι → Set PacketPoint} (hΩ : ∀ k ∈ K, ∀ j ∈ H k, (Ω k j).Nonempty)
    {L c : ℝ} (hL : 0 < L) {z y : Phase} (hz : z ∈ periodicTraceCore K H Ω (c * L))
    (h₁ : z.1 ≤ y.1 + 1) (h₂ : y.1 ≤ z.1 + 1) (hnear : periodicDyadicPhaseDistance z y < L) :
    y.1 ∈ K ∧ ∃ j ∈ H y.1, ∃ b : Bool, periodicDyadicTraceCollar hL Ω y.1 j
      (y.2.1, if b then -y.2.2 else y.2.2) ≤ (c + 2) * L := by
  obtain ⟨hk, j, hj, b, hdist⟩ := mem_periodicTraceCore.mp hz y.1 h₁ h₂
  exact ⟨hk, j, hj, b, periodicTraceCollar_buffer_upper hL (hΩ y.1 hk j hj) h₂ hnear b hdist⟩

theorem periodicDyadicTraceCollar_exterior_buffer {ι : Type*} {K : Finset ℤ} {H : ℤ → Finset ι}
    {Ω : ℤ → ι → Set PacketPoint} (hΩ : ∀ k ∈ K, ∀ j ∈ H k, (Ω k j).Nonempty)
    {L c : ℝ} (hL : 0 < L) {z y : Phase} (hz : z ∈ periodicTraceExterior K H Ω ((c + 4) * L))
    (h₁ : z.1 ≤ y.1 + 1) (h₂ : y.1 ≤ z.1 + 1) (hnear : periodicDyadicPhaseDistance z y < L)
    (hk : y.1 ∈ K) (j : ι) (hj : j ∈ H y.1) (b : Bool) :
    c ≤ periodicDyadicTraceCollar hL Ω y.1 j (y.2.1, if b then -y.2.2 else y.2.2) / L :=
  periodicTraceCollar_buffer_lower hL (hΩ y.1 hk j hj) h₂ hnear b
    (mem_periodicTraceExterior.mp hz y.1 hk h₁ h₂ j hj b)

theorem notMem_periodicTraceExterior_iff {ι : Type*} {K : Finset ℤ} {H : ℤ → Finset ι}
    {Ω : ℤ → ι → Set PacketPoint} {radius : ℝ} {z : Phase} :
    z ∉ periodicTraceExterior K H Ω radius ↔
      ∃ k ∈ K, z.1 ≤ k + 1 ∧ k ≤ z.1 + 1 ∧ ∃ j ∈ H k, ∃ b : Bool,
        periodicPacketTraceDistance (periodicDyadicScale k) (Ω k j)
          (z.2.1, if b then -z.2.2 else z.2.2) < radius := by
  rw [mem_periodicTraceExterior]
  push Not
  rfl

/-- A retained transition cell meets an outer collar in its output, on
    one of the adjacent active slices and with a definite frequency label. -/
theorem exists_trace_of_mem_periodicTransitionCell {ι : Type*} {K : Finset ℤ} {H : ℤ → Finset ι}
    {Ω : ℤ → ι → Set PacketPoint} {L radius : ℝ} {core : Set Phase}
    (hcore : MeasurableSet core) (hext : MeasurableSet (periodicTraceExterior K H Ω radius))
    {i : Bool × (WaveVector × WaveVector × WaveVector)} {a b c : ℕ}
    {z : PacketPoint × PacketPoint × PacketPoint}
    (hz : z ∈ periodicTransitionCell L core (periodicTraceExterior K H Ω radius) hcore hext i a b c) :
    ∃ k ∈ K, (c : ℤ) ≤ k + 1 ∧ k ≤ (c : ℤ) + 1 ∧ ∃ j ∈ H k, ∃ sign : Bool,
      periodicPacketTraceDistance (periodicDyadicScale k) (Ω k j)
        (z.2.2.1, if sign then -z.2.2.2 else z.2.2.2) < radius := by
  have htrans := (PeriodicConvectionCollarRegions.mem_ofCoreExterior_transition L i.1 core
      (periodicTraceExterior K H Ω radius) hcore hext a b c z).mp hz.1
  exact notMem_periodicTraceExterior_iff.mp htrans.1.2

/-- A nonzero signed registry pairing has a nonempty retained cell. -/
theorem exists_mem_periodicTransitionCell_of_run_ne_zero {r L q : ℝ} {S : Finset ℕ}
    {f v : ℝ → Fin 3 → PeriodicMeanZeroL2} {core exterior : Set Phase}
    {hcore : MeasurableSet core} {hexterior : MeasurableSet exterior}
    {i : Bool × (WaveVector × WaveVector × WaveVector)}
    (hwork : periodicTransitionCellRun r L S f v core exterior hcore hexterior i q ≠ 0) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, (periodicTransitionCell L core exterior hcore hexterior i a b c).Nonempty := by
  classical
  by_contra! h
  have hzero (t : ℝ) : periodicDyadicConvectionAnalysisSum S
      (periodicMixedConvectionSignals (f t) (v t) i.1)
      (fun a b c => (periodicTransitionCell L core exterior hcore hexterior i a b c).indicator
        (fun _ => (1 : ℂ))) = 0 := by
    unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
    simp [h a ha b hb c hc, periodicDyadicSelectedConvectionForm]
  exact hwork (by simp [periodicTransitionCellRun, hzero])

private theorem measurable_periodicDyadicTraceCollar {ι : Type*} {L : ℝ} (hL : 0 < L)
    {Ω : ℤ → ι → Set PacketPoint} {k : ℤ} {j : ι} (hΩ : (Ω k j).Nonempty) :
    Measurable (periodicDyadicTraceCollar hL Ω k j) :=
  periodicTraceCollar_measurable (periodicDyadicScale_pos k) hL hΩ

open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- Apply the recurrent crossing theorem with the regions and smooth
    profiles obtained from the traces. A retained marked set grows
    strictly inside the fixed registry after this crossing. The
    inactive-shell alternative identifies power that increasing the
    amplitude of this hull cannot recover. -/
theorem FourierFrontierInterval.exists_traceCollar_first_registry_parent
    {ι : Type*} {T ν : ℝ} {u : Velocity} {base : Space}
    (w : FourierFrontierInterval (T := T) (ν := ν) u base)
    {u₀ : Space → Space} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    {r M R scale reset : ℝ} (hr : r ∈ Ico 0 T) (hrs : r < w.paid.right)
    (hR : 0 < R) (hscale : 0 < scale) (hband : w.paid.scale ≤ R * scale)
    (hfloor : 4 * M ≤ w.parameter ^ 3)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r)) M ≤ reset)
    (hgap : reset < fourierFrontierEnergy ν / R / 4) (m : ℕ) (hm : 0 < m) :
    let s := w.paid.right
    ∃ K : Finset ℤ, (∀ k ∈ K, M ≤ periodicDyadicScale k) ∧
      (∀ n ∈ w.output, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) ∧
      ∃ N : ℕ, ∃ L : ℝ, ∃ hL : 1 ≤ L, ∃ τ > (0 : ℝ), ∃ deficit > (0 : ℝ), ∃ frontier > (0 : ℝ),
      ∃ packets : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels packets
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
      (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
        ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
      ∀ (labels : Finset ι) (H : ℤ → Finset ι) (Ω : ℤ → ι → Set PacketPoint),
      (∀ k ∈ K, ∀ j ∈ H k, (Ω k j).Nonempty) → (∀ k ∈ K, (H k).Nonempty) →
      ∃ A₀ : ℝ, ∃ hA₀ : 0 ≤ A₀,
      ∀ (K' : Finset ℤ), K ⊆ K' → (∀ k ∈ K', M ≤ periodicDyadicScale k) →
      ∀ (H' : ℤ → Finset ι), (∀ k ∈ K, H k ⊆ H' k) → (∀ k ∈ K', H' k ⊆ labels) →
      ∀ (hΩ' : ∀ k ∈ K', ∀ j ∈ H' k, (Ω k j).Nonempty),
      ∀ (E : Finset WaveVector), w.output ⊆ E → ∀ hE₀ : (0 : WaveVector) ∉ E,
      (∀ n, -n ∈ E ↔ n ∈ E) → (∀ k ∈ K', periodicDyadicBandModes k ⊆ E) →
      let ρ := periodicDyadicTraceCollar (zero_lt_one.trans_le hL) Ω
      let hρ' : ∀ k ∈ K', ∀ j ∈ H' k, Measurable (ρ k j) :=
        fun k hk j hj => measurable_periodicDyadicTraceCollar _ (hΩ' k hk j hj)
      let Ereg := E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
      let Ereg₀ : (0 : WaveVector) ∉ Ereg := by
        simp only [Ereg, Finset.mem_union, Finset.mem_biUnion]
        exact fun h => h.elim hE₀ (fun ⟨k, _, hk⟩ => periodicDyadicBandModes_zero_notMem k hk)
      let D := retainedRegistryInputModes N Ereg
      ((∀ k ∈ K', (H' k).Nonempty) →
        ∃ j ∈ U, deficit ^ 2 ≤ 16 * (∑ i : Fin 3,
          ∫ z in {z : Phase | z.1 ∉ K'}, ‖periodicDyadicGaussianIsometry
            (periodicSolenoidalSectionSignal Ereg Ereg₀ (ownershipInverseGradientPacket D j) i) z‖ ^ 2
            ∂periodicMultiscaleMeasure) ∧
          ∀ Λ : ℝ, (∀ n ∈ D, Λ ≤ frequencyMagnitude n → ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K') →
          deficit ^ 2 ≤ 16 * (∑ i : Fin 3,
            ∫ z in {z : Phase | z.1 ∉ K'}, ‖periodicDyadicGaussianIsometry
              (periodicSolenoidalSectionSignal Ereg Ereg₀
                (ownershipInverseGradientPacket (D.filter (fun n => frequencyMagnitude n < Λ)) j) i) z‖ ^ 2
              ∂periodicMultiscaleMeasure)) ∧
      ∀ (A' : ℝ) (hA' : A₀ ≤ A'),
      let core := periodicTraceCore K' H' Ω L
      let exterior := periodicTraceExterior K' H' Ω
        ((A' + Real.log (2 + A' * ((2 * labels.card : ℕ) : ℝ)) + 4) * L)
      let hcore := measurableSet_periodicTraceCore hΩ' L
      let hexterior := measurableSet_periodicTraceExterior hΩ' _
      let a := periodicPairedSoftUnionMask K' H' ρ A' L
      let ha := periodicPairedSoftUnionMask_measurable K' H' ρ A' L hρ'
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K' H' ρ (L := L) (hA₀.trans hA')
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let f (t : ℝ) := periodicSolenoidalSectionSignal Ereg Ereg₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal Ereg Ereg₀ a ha ha₁ (c t)
      let cap := 1 + ∑ n ∈ Ereg, frequencyMagnitude n
      ∃ S ⊆ Finset.range N,
        let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
        ∃ i ∈ periodicTransitionLabels L N, ∃ q ∈ Ioo r s, |run i q| = τ ∧
          (∀ j ∈ periodicTransitionLabels L N, ∀ t ∈ Ico r q, |run j t| < τ) ∧
          PeriodicRegistryInputParent hu Ereg cap r q τ ∧
          (∃ a₁ ∈ S, ∃ a₂ ∈ S, ∃ a₃ ∈ S, ∃ z ∈ periodicTransitionCell L core exterior hcore hexterior i a₁ a₂ a₃,
            ∃ k ∈ K', (a₃ : ℤ) ≤ k + 1 ∧ k ≤ (a₃ : ℤ) + 1 ∧ ∃ j ∈ H' k, ∃ b : Bool,
              periodicPacketTraceDistance (periodicDyadicScale k) (Ω k j)
                (z.2.2.1, if b then -z.2.2.2 else z.2.2.2) <
                (A' + Real.log (2 + A' * ((2 * labels.card : ℕ) : ℝ)) + 4) * L) ∧
          ∀ (marked : Finset OwnershipInputPacketIndex), marked ⊆ U →
          (∀ j ∈ marked,
            let f := periodicSolenoidalSectionSignal Ereg Ereg₀
              (ownershipInverseGradientPacket D j)
            16 * (∑ i : Fin 3, ∫ z, (1 - a z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
              ∂periodicMultiscaleMeasure) ≤ deficit ^ 2) →
          ∃ P ⊆ U, marked ⊂ marked ∪ P ∧ marked ∪ P ⊆ U ∧
            (∀ z ∈ P, z ∉ marked ∧ (ownershipInputPacketModes z ∩ D).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  classical
  intro s
  obtain ⟨K, hK, hcover, N, hreg⟩ := w.exists_pairedSoftUnion_first_registry_parent (ι := ι)
    hu hν hu₀ hmean hr hrs hR hscale hband hfloor hreset hgap m hm
  obtain ⟨L, hL, τ, hτ, deficit, hdeficit, frontier, hfrontier, packets, records, hcard, hrecords, hfind⟩ :=
    hreg (B := 1) (J := 1) (cIn := 3) (cOut := 1) zero_le_one zero_le_one zero_lt_one
  refine ⟨K, hK, hcover, N, L, hL, τ, hτ, deficit, hdeficit, frontier, hfrontier, packets,
    records, hcard, hrecords, ?_⟩
  intro labels H Ω hΩ hH
  have hL₀ := zero_lt_one.trans_le hL
  let ρ := periodicDyadicTraceCollar hL₀ Ω
  obtain ⟨A₀, hA₀, hcross⟩ := hfind H ρ
    (fun k hk j hj => measurable_periodicDyadicTraceCollar hL₀ (hΩ k hk j hj)) hH
  refine ⟨A₀, hA₀, ?_⟩
  intro K' hKK hK'M H' hHH hlabels hΩ' E hSE hE₀ hER hEK
  let count := 2 * labels.card
  have hcount (k : ℤ) (hk : k ∈ K') :
      ((H' k).product (Finset.univ : Finset Bool)).card ≤ count := by
    have he := Finset.card_product (H' k) (Finset.univ : Finset Bool)
    change ((H' k).product (Finset.univ : Finset Bool)).card =
      (H' k).card * (Finset.univ : Finset Bool).card at he
    rw [he, Finset.card_univ, Fintype.card_bool]
    exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card (hlabels k hk)))
  have hsmooth k hk j hj q := periodicTraceCollar_contDiff (periodicDyadicScale_pos k) hL₀ (hΩ' k hk j hj) q
  have hgrad k hk j hj i q x := periodicTraceCollar_fderiv_basis_le
    (periodicDyadicScale_pos k) hL₀ (hΩ' k hk j hj) i q x
  have hvar (k : ℤ) (hk : k ∈ K') (z y : PacketPoint)
      (hne : periodicPacketDistance (periodicDyadicScale k) z y < L) (j : ι) (hj : j ∈ H' k) :
      ρ k j y - ρ k j z ≤ 1 * L := by
    rw [one_mul]
    exact ((abs_sub_le_iff.mp (periodicTraceCollar_abs_sub_le (periodicDyadicScale_pos k) hL₀
      (hΩ' k hk j hj) z y)).2.trans hne.le)
  let cOut (A' : ℝ) := A' + Real.log (2 + A' * (count : ℝ))
  let core := periodicTraceCore K' H' Ω L
  let exterior (A' : ℝ) := periodicTraceExterior K' H' Ω ((cOut A' + 4) * L)
  have hcore := measurableSet_periodicTraceCore hΩ' L
  have hexterior (A' : ℝ) := measurableSet_periodicTraceExterior hΩ' ((cOut A' + 4) * L)
  have hρ' (k : ℤ) (hk : k ∈ K') (j : ι) (hj : j ∈ H' k) : Measurable (ρ k j) :=
    measurable_periodicDyadicTraceCollar hL₀ (hΩ' k hk j hj)
  have hi (z : Phase) (hz : z ∈ core) (y : Phase) (h₁ : z.1 ≤ y.1 + 1) (h₂ : y.1 ≤ z.1 + 1)
      (hne : periodicDyadicPhaseDistance z y < L) :
      y.1 ∈ K' ∧ ∃ j ∈ H' y.1, ∃ b : Bool,
        ρ y.1 j (y.2.1, if b then -y.2.2 else y.2.2) ≤ 3 * L := by
    have hz' : z ∈ periodicTraceCore K' H' Ω ((1 : ℝ) * L) := by simpa [core] using hz
    simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using
      periodicDyadicTraceCollar_core_buffer hΩ' hL₀ hz' h₁ h₂ hne
  have ho (A' : ℝ) (z : Phase) (hz : z ∈ exterior A') (y : Phase) (h₁ : z.1 ≤ y.1 + 1) (h₂ : y.1 ≤ z.1 + 1)
      (hne : periodicDyadicPhaseDistance z y < L) (hk : y.1 ∈ K') (j : ι) (hj : j ∈ H' y.1) (b : Bool) :
      1 * A' + Real.log (2 + A' * (count : ℝ)) ≤ ρ y.1 j (y.2.1, if b then -y.2.2 else y.2.2) / L := by
    rw [one_mul]
    exact periodicDyadicTraceCollar_exterior_buffer hΩ' hL₀ hz h₁ h₂ hne hk j hj b
  have hcrossAt (A' : ℝ) (hA' : A₀ ≤ A') :=
    hcross A' hA' K' hKK hK'M H' hHH E hSE hE₀ hER hEK hsmooth
      (fun k hk j hj i q x => by simpa only [one_mul] using hgrad k hk j hj i q x)
      hvar hcount hρ' core (exterior A') hcore (hexterior A') hi (ho A')
  let Ereg := E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
  have hEreg₀ : (0 : WaveVector) ∉ Ereg := by
    simp only [Ereg, Finset.mem_union, Finset.mem_biUnion]
    exact fun h => h.elim hE₀ (fun ⟨k, _, hk⟩ => periodicDyadicBandModes_zero_notMem k hk)
  let D := retainedRegistryInputModes N Ereg
  let U := ownershipRegistryInputLabels packets
  let g (j : OwnershipInputPacketIndex) (i : Fin 3) := periodicDyadicGaussianIsometry
    (periodicSolenoidalSectionSignal Ereg hEreg₀ (ownershipInverseGradientPacket D j) i)
  refine ⟨?_, ?_⟩
  · intro hH'
    obtain ⟨j, hj, hmass⟩ := exists_inactive_power_ge_of_periodicPairedSoftUnion_deficit
      K' H' ρ L hρ' hH' U g (threshold := deficit ^ 2) (by
        filter_upwards [(tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ))) A₀] with n hn
        by_contra! hsmall
        obtain ⟨S, _, i, _, q, _, _, _, _, hcluster⟩ := hcrossAt n hn
        obtain ⟨P, hPU, ⟨j, hj⟩, hfresh, _⟩ := hcluster U (fun j hj _ => hsmall j hj)
        exact (hfresh j hj).1 (hPU hj))
    refine ⟨j, hj, hmass, ?_⟩
    intro Λ hcover
    let gLow (i : Fin 3) := periodicDyadicGaussianIsometry
      (periodicSolenoidalSectionSignal Ereg hEreg₀
        (ownershipInverseGradientPacket (D.filter (fun n => frequencyMagnitude n < Λ)) j) i)
    let inactive : Set Phase := {z | z.1 ∉ K'}
    have hInactive : MeasurableSet inactive := (K'.finite_toSet.measurableSet.preimage measurable_fst).compl
    have heq (i : Fin 3) : (∫ z in inactive, ‖g j i z‖ ^ 2 ∂periodicMultiscaleMeasure) =
        ∫ z in inactive, ‖gLow i z‖ ^ 2 ∂periodicMultiscaleMeasure := by
      have he := periodicDyadic_inverseGradientPacket_ae_eq_lowCut_off_cover K'
        (Finset.filter_subset _ _ : D ⊆ Ereg) hEreg₀ Λ hcover j i
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hInactive] with z hz hm
      exact congrArg (fun w : ℂ => ‖w‖ ^ 2) (hz hm)
    change deficit ^ 2 ≤ 16 * (∑ i : Fin 3,
      ∫ z in inactive, ‖g j i z‖ ^ 2 ∂periodicMultiscaleMeasure) at hmass
    change deficit ^ 2 ≤ 16 * (∑ i : Fin 3,
      ∫ z in inactive, ‖gLow i z‖ ^ 2 ∂periodicMultiscaleMeasure)
    exact hmass.trans_eq (congrArg (fun x : ℝ => 16 * x) (Finset.sum_congr rfl fun i _ => heq i))
  intro A' hA'
  obtain ⟨S, hS, i, hI, q, hq, hhit, hfirst, hparent, hcluster⟩ := hcrossAt A' hA'
  have hwork := fun hzero => hτ.ne' (hhit.symm.trans (abs_eq_zero.mpr hzero))
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, z, hz⟩ := exists_mem_periodicTransitionCell_of_run_ne_zero hwork
  refine ⟨S, hS, i, hI, q, hq, hhit, hfirst, hparent,
    ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, z, hz, exists_trace_of_mem_periodicTransitionCell hcore (hexterior A') hz⟩,
    ?_⟩
  intro marked hmarked hretain
  obtain ⟨P, hPU, hP, hfresh, hrecord⟩ := hcluster marked (fun j hj _ => hretain j hj)
  refine ⟨P, hPU, ?_, Finset.union_subset hmarked hPU, hfresh, hrecord⟩
  obtain ⟨j, hj⟩ := hP
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
  intro he
  exact (hfresh j hj).1 (he.symm ▸ Finset.mem_union_right marked hj)

end NavierStokes
