import PeriodicFloorTaylorQueue

/-!
# Canonical enlargement of finite trace families

Use the phase cutoff of the signed convection form to attach both input
projections to each output trace. Copy each projected point to the
adjacent analysis slices used by the reproducing kernel.
-/

open Set MeasureTheory

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector

/-- The seed trace and both incident inputs in the retained shell sum.
    Each point is copied to the adjacent analysis slices. -/
def periodicCanonicalTrace (S : Finset ℕ) (width : ℝ) (seed : ℕ → Set PacketPoint)
    (k : ℤ) : Set PacketPoint :=
  {p | (∃ c ∈ S, (c : ℤ) ≤ k + 1 ∧ k ≤ (c : ℤ) + 1 ∧ p ∈ seed c) ∨
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ x y z : PacketPoint,
      z ∈ seed c ∧ periodicDyadicConvectionPhaseDistance a b c x y z < width ∧
        ((p = x ∧ (a : ℤ) ≤ k + 1 ∧ k ≤ (a : ℤ) + 1) ∨
         (p = y ∧ (b : ℤ) ≤ k + 1 ∧ k ≤ (b : ℤ) + 1))}

/-- The enlarged trace uses a fixed finite modulation set on every
    retained slice when the seed traces have finite modulation support. -/
theorem mem_waveBox_of_mem_periodicCanonicalTrace
    {S : Finset ℕ} {width : ℝ} {seed : ℕ → Set PacketPoint} {k : ℤ} {p : PacketPoint}
    {N B : ℕ} (hwidth : 0 ≤ width) (hS : ∀ c ∈ S, c ≤ N)
    (hseed : ∀ c ∈ S, ∀ z ∈ seed c, z.2 ∈ waveBox B)
    (hp : p ∈ periodicCanonicalTrace S width seed k) :
    p.2 ∈ waveBox (max B ⌈width * periodicDyadicScale (N : ℤ)⌉₊) := by
  rcases hp with ⟨c, hc, _, _, hz⟩ | ⟨a, ha, b, hb, c, hc, x, y, z, _, hnear, hp⟩
  · exact mem_waveBox.mpr fun i => ((mem_waveBox.mp (hseed c hc p hz)) i).trans
      (by exact_mod_cast le_max_left B ⌈width * periodicDyadicScale (N : ℤ)⌉₊)
  · let W := waveBox ⌈width * periodicDyadicScale (N : ℤ)⌉₊
    have hfreq : (x.2, y.2, z.2) ∈ W.product (W.product W) :=
      modulation_mem_waveBox_of_near_convection hwidth (hS a ha) (hS b hb) (hS c hc) (z := (x, y, z)) hnear
    have hp' : p.2 ∈ W := by
      rcases hp with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · exact (Finset.mem_product.mp hfreq).1
      · exact (Finset.mem_product.mp (Finset.mem_product.mp hfreq).2).1
    exact mem_waveBox.mpr fun i => ((mem_waveBox.mp hp') i).trans
      (by exact_mod_cast le_max_right B ⌈width * periodicDyadicScale (N : ℤ)⌉₊)

/-- The time-independent phase centers of the coherent labels in an
    event. These are the labels used by the spatial packet analysis at
    every time in its recorded interval. -/
def floorTaylorEventPacketSeed (e : FloorTaylorEvent) (k : ℕ) : Set PacketPoint :=
  {p | ∃ j ∈ e.1, ∃ d : PeriodicDiscretePhase periodicDyadicGridSize,
    j.1 = Sum.inr d ∧ d.1 = (k : ℤ) ∧ p = (periodicPacketGridPoint d.2.1, d.2.2)}

/-- The annular witness in a Taylor insertion rules out the zero-mode
    label and provides its actual periodic grid phase. -/
theorem floorTaylorEventPacketSeed_of_annular_hit {e : FloorTaylorEvent} {j : OwnershipInputPacketIndex}
    (hj : j ∈ e.1) {M : ℝ} (hband : (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty) :
    ∃ k : ℕ, periodicDyadicScale k < M ∧ ∃ d : PeriodicDiscretePhase periodicDyadicGridSize,
      j.1 = Sum.inr d ∧ d.1 = (k : ℤ) ∧
        (periodicPacketGridPoint d.2.1, d.2.2) ∈ floorTaylorEventPacketSeed e k := by
  obtain ⟨n, hn⟩ := hband
  obtain ⟨hjmode, hcut⟩ := Finset.mem_inter.mp hn
  have hgauss : ∃ d, j.1 = Sum.inr d := by
    cases h : j.1 with
    | inl a =>
      have hzero : n = 0 := by
        simpa only [ownershipInputPacketModes, h, Sum.elim_inl, Finset.mem_singleton] using hjmode
      exact (zero_notMem_annularCutoffModes M (hzero ▸ hcut)).elim
    | inr d => exact ⟨d, rfl⟩
  obtain ⟨d, hd⟩ := hgauss
  have hmode : n ∈ periodicDyadicBandModes d.1 := by
    simpa only [ownershipInputPacketModes, hd, Sum.elim_inr] using hjmode
  have hk : 0 < d.1 := lt_of_not_ge fun h => by
    rw [periodicDyadicBandModes_eq_empty_of_nonpos h] at hmode
    exact Finset.notMem_empty _ hmode
  let k := d.1.toNat
  have hdk : d.1 = (k : ℤ) := (Int.toNat_of_nonneg hk.le).symm
  refine ⟨k, ?_, d, hd, hdk, ⟨j, hj, d, hd, hdk, rfl⟩⟩
  rw [← hdk]
  exact (mem_periodicDyadicBandModes.mp hmode).1.trans_le (mem_annularCutoffModes.mp hcut).2

/-- A Taylor event contributes one trace tag on a slice precisely when
    the canonical enlargement of that event meets the slice. -/
noncomputable def floorTaylorCanonicalTraceTags {γ : Type*} (S : Finset ℕ) (width : ℝ)
    (seed : FloorTaylorEvent → ℕ → Set PacketPoint) (e : FloorTaylorEvent) (k : ℤ) :
    Finset (γ ⊕ FloorTaylorEvent) := by
  classical
  exact if (periodicCanonicalTrace S width (seed e) k).Nonempty then {Sum.inr e} else ∅

def floorTaylorCanonicalTraceSets {γ : Type*} (S : Finset ℕ) (width : ℝ)
    (base : ℤ → γ → Set PacketPoint) (seed : FloorTaylorEvent → ℕ → Set PacketPoint)
    (k : ℤ) : γ ⊕ FloorTaylorEvent → Set PacketPoint :=
  Sum.elim (base k) (fun e => periodicCanonicalTrace S width (seed e) k)

noncomputable def floorTaylorCanonicalHull {γ : Type*} (S : Finset ℕ) (width : ℝ)
    (base : ℤ → Finset γ) (seed : FloorTaylorEvent → ℕ → Set PacketPoint)
    (events active : Finset FloorTaylorEvent) : ℤ → Finset (γ ⊕ FloorTaylorEvent) :=
  floorTaylorQueueHull (fun k => (base k).map ⟨Sum.inl, Sum.inl_injective⟩)
    (floorTaylorCanonicalTraceTags S width seed) events active

/-- The concrete event assignment supplies the nonemptiness hypothesis
    used to define all collars for the Taylor queue. -/
theorem floorTaylorCanonicalTraceSets_nonempty {γ : Type*} (K : Finset ℤ) (S : Finset ℕ) (width : ℝ)
    (base : ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint) (hΩ : ∀ k ∈ K, ∀ j ∈ base k, (Ω k j).Nonempty)
    (seed : FloorTaylorEvent → ℕ → Set PacketPoint) (events active : Finset FloorTaylorEvent)
    (k : ℤ) (hk : k ∈ K) (j : γ ⊕ FloorTaylorEvent)
    (hj : j ∈ floorTaylorCanonicalHull S width base seed events active k) :
    (floorTaylorCanonicalTraceSets S width Ω seed k j).Nonempty := by
  classical
  letI : DecidableEq (γ ⊕ FloorTaylorEvent) := Classical.decEq _
  letI : DecidableEq FloorTaylorEvent := Classical.decEq _
  let embed : γ ↪ γ ⊕ FloorTaylorEvent := ⟨Sum.inl, Sum.inl_injective⟩
  have hj' : j ∈ (base k).map embed ∨ j ∈ (active ∩ events).biUnion (fun e => floorTaylorCanonicalTraceTags S width seed e k) :=
    Finset.mem_union.mp hj
  rcases hj' with hbase | hevent
  · obtain ⟨i, hi, hij⟩ := Finset.mem_map.mp hbase
    have heq : Sum.inl i = j := hij
    rw [← heq]
    exact hΩ k hk i hi
  · obtain ⟨e, _, hj⟩ := Finset.mem_biUnion.mp hevent
    unfold floorTaylorCanonicalTraceTags at hj
    split_ifs at hj with he
    · obtain rfl : j = Sum.inr e := Finset.mem_singleton.mp hj
      exact he
    · exact (Finset.notMem_empty _ hj).elim

/-- Canonical event traces supply a shoulder in every band of a marked
    packet retained by the finite cut, provided those bands lie in the
    allowed shell set. -/
theorem floorTaylorCanonicalHull_covers_selected_input_bands_of_subset {γ : Type*} (K : Finset ℤ)
    (S : Finset ℕ) (hS : K.image Int.toNat ⊆ S) (width : ℝ)
    (base : ℤ → Finset γ) (events active : Finset FloorTaylorEvent) (hactive : active ⊆ events)
    (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D)
    (selected : Finset OwnershipInputPacketIndex) (hselected : selected ⊆ floorTaylorQueueMarks active)
    (hcover : ∀ j ∈ selected, ∀ n ∈ D ∩ ownershipInputPacketModes j,
      ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) :
    let H := floorTaylorCanonicalHull S width base floorTaylorEventPacketSeed events active
    ∀ j ∈ selected, ∀ n ∈ D ∩ ownershipInputPacketModes j,
      ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K ∧ (H k).Nonempty := by
  classical
  intro H j hj n hn k hk
  obtain ⟨e, he, hje⟩ := Finset.mem_biUnion.mp (hselected hj)
  obtain ⟨hnD, hnMode⟩ := Finset.mem_inter.mp hn
  have hn₀ : n ≠ 0 := fun h => hD₀ (h ▸ hnD)
  have hcut : (ownershipInputPacketModes j ∩ annularCutoffModes (frequencyMagnitude n)).Nonempty :=
    ⟨n, Finset.mem_inter.mpr ⟨hnMode, mem_annularCutoffModes.mpr ⟨hn₀, le_rfl⟩⟩⟩
  obtain ⟨d, _, p, hp, hpd, hseed⟩ := floorTaylorEventPacketSeed_of_annular_hit hje hcut
  have hnd : n ∈ periodicDyadicBandModes (d : ℤ) := by
    simpa only [ownershipInputPacketModes, hp, Sum.elim_inr, hpd] using hnMode
  have hdK : (d : ℤ) ∈ K := hcover j hj n hn (d : ℤ) hnd
  have hdS : d ∈ S := hS (Finset.mem_image.mpr ⟨(d : ℤ), hdK, Int.toNat_natCast d⟩)
  have hd₁ : (d : ℤ) ≤ k + 1 := by
    by_contra! h
    exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show k + 2 ≤ (d : ℤ) by omega)) hk hnd
  have hd₂ : k ≤ (d : ℤ) + 1 := by
    by_contra! h
    exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show (d : ℤ) + 2 ≤ k by omega)) hnd hk
  have htrace : (periodicCanonicalTrace S width (floorTaylorEventPacketSeed e) k).Nonempty :=
    ⟨_, Or.inl ⟨d, hdS, hd₁, hd₂, hseed⟩⟩
  have htag : (Sum.inr e : γ ⊕ FloorTaylorEvent) ∈ floorTaylorCanonicalTraceTags S width floorTaylorEventPacketSeed e k := by
    simp only [floorTaylorCanonicalTraceTags, if_pos htrace, Finset.mem_singleton]
  exact ⟨hcover j hj n hn k hk, ⟨Sum.inr e, floorTaylorQueueHull_retains_event
    (fun l => (base l).map ⟨Sum.inl, Sum.inl_injective⟩) (floorTaylorCanonicalTraceTags S width floorTaylorEventPacketSeed)
    events active (hactive he) he k htag⟩⟩

theorem floorTaylorCanonicalHull_covers_selected_input_bands {γ : Type*} (K : Finset ℤ) (width : ℝ)
    (base : ℤ → Finset γ) (events active : Finset FloorTaylorEvent) (hactive : active ⊆ events)
    (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D)
    (selected : Finset OwnershipInputPacketIndex) (hselected : selected ⊆ floorTaylorQueueMarks active)
    (hcover : ∀ j ∈ selected, ∀ n ∈ D ∩ ownershipInputPacketModes j,
      ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) :
    let S := K.image Int.toNat
    let H := floorTaylorCanonicalHull S width base floorTaylorEventPacketSeed events active
    ∀ j ∈ selected, ∀ n ∈ D ∩ ownershipInputPacketModes j,
      ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K ∧ (H k).Nonempty :=
  floorTaylorCanonicalHull_covers_selected_input_bands_of_subset K _ Finset.Subset.rfl width
    base events active hactive D hD₀ selected hselected hcover

theorem floorTaylorCanonicalHull_covers_marked_input_bands {γ : Type*} (K : Finset ℤ) (width : ℝ)
    (base : ℤ → Finset γ) (events active : Finset FloorTaylorEvent) (hactive : active ⊆ events)
    (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D)
    (hcover : ∀ j ∈ floorTaylorQueueMarks active, ∀ n ∈ D ∩ ownershipInputPacketModes j,
      ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) :
    let S := K.image Int.toNat
    let H := floorTaylorCanonicalHull S width base floorTaylorEventPacketSeed events active
    ∀ j ∈ floorTaylorQueueMarks active, ∀ n ∈ D ∩ ownershipInputPacketModes j,
      ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K ∧ (H k).Nonempty :=
  floorTaylorCanonicalHull_covers_selected_input_bands K width base events active hactive D hD₀
    (floorTaylorQueueMarks active) Finset.Subset.rfl hcover

/-- Once the event is active, its output trace and both inputs of every
    retained near interaction lie in the core, on shells with full
    adjacent-slice coverage. -/
theorem floorTaylorQueueHull_canonical_interaction_core {γ : Type*} (K : Finset ℤ)
    (S : Finset ℕ) (width : ℝ) (base : ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint)
    (seed : FloorTaylorEvent → ℕ → Set PacketPoint) (events active : Finset FloorTaylorEvent)
    {e : FloorTaylorEvent} (he : e ∈ events) (hactive : e ∈ active)
    (hK : ∀ k ∈ S, ∀ l : ℤ, (k : ℤ) ≤ l + 1 → l ≤ (k : ℤ) + 1 → l ∈ K)
    {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) {x y z : PacketPoint}
    (hz : z ∈ seed e c) (hnear : periodicDyadicConvectionPhaseDistance a b c x y z < width)
    {radius : ℝ} (hradius : 0 ≤ radius) :
    let H := floorTaylorCanonicalHull S width base seed events active
    let core := periodicTraceCore K H (floorTaylorCanonicalTraceSets S width Ω seed) radius
    ((a : ℤ), x) ∈ core ∧ ((b : ℤ), y) ∈ core ∧ ((c : ℤ), z) ∈ core := by
  classical
  intro H core
  have hmem (d : ℕ) (hd : d ∈ S) (w : PacketPoint)
      (hw : ∀ l : ℤ, (d : ℤ) ≤ l + 1 → l ≤ (d : ℤ) + 1 → w ∈ periodicCanonicalTrace S width (seed e) l) :
      ((d : ℤ), w) ∈ core := by
    apply mem_periodicTraceCore_of_trace hradius
    intro l h₁ h₂
    have hw' := hw l h₁ h₂
    have htag : (Sum.inr e : γ ⊕ FloorTaylorEvent) ∈ floorTaylorCanonicalTraceTags S width seed e l := by
      simp only [floorTaylorCanonicalTraceTags, if_pos (show (periodicCanonicalTrace S width (seed e) l).Nonempty from ⟨w, hw'⟩),
        Finset.mem_singleton]
    have hH : (Sum.inr e : γ ⊕ FloorTaylorEvent) ∈ H l :=
      floorTaylorQueueHull_retains_event (fun k => (base k).map ⟨Sum.inl, Sum.inl_injective⟩)
        (floorTaylorCanonicalTraceTags S width seed) events active he hactive l htag
    exact ⟨hK d hd l h₁ h₂, Sum.inr e, hH, false, hw'⟩
  exact ⟨hmem a ha x (fun _ h₁ h₂ => Or.inr ⟨a, ha, b, hb, c, hc, x, y, z, hz, hnear, Or.inl ⟨rfl, h₁, h₂⟩⟩),
    hmem b hb y (fun _ h₁ h₂ => Or.inr ⟨a, ha, b, hb, c, hc, x, y, z, hz, hnear, Or.inr ⟨rfl, h₁, h₂⟩⟩),
    hmem c hc z (fun _ h₁ h₂ => Or.inl ⟨c, hc, h₁, h₂, hz⟩)⟩

set_option maxHeartbeats 1000000 in
/-- Apply the weighted coefficient estimates to the actual trace mask
    of any reachable hull. The exterior radius uses one reflected count
    from the full event universe, common to every queue state. -/
theorem exists_floorTaylorCanonicalHull_coefficient_bounds {γ : Type*} (m : ℕ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (K : Finset ℤ) (S : Finset ℕ) (width : ℝ) (base : ℤ → Finset γ)
        (Ω : ℤ → γ → Set PacketPoint) (hΩ : ∀ k ∈ K, ∀ j ∈ base k, (Ω k j).Nonempty)
        (seed : FloorTaylorEvent → ℕ → Set PacketPoint) (events active : Finset FloorTaylorEvent)
        {A L : ℝ} (hA : 0 ≤ A) (hL : 0 < L),
      let H := floorTaylorCanonicalHull S width base seed events active
      let traces := floorTaylorCanonicalTraceSets S width Ω seed
      let count := K.sup fun k =>
        ((floorTaylorCanonicalHull S width base seed events events k).product (Finset.univ : Finset Bool)).card
      let core := periodicTraceCore K H traces L
      let exterior := periodicTraceExterior K H traces ((A + Real.log (2 + A * (count : ℝ)) + 4) * L)
      let ρ := periodicDyadicTraceCollar hL traces
      let a := periodicPairedSoftUnionMask K H ρ A L
      let hρ (k : ℤ) (hk : k ∈ K) (j : γ ⊕ FloorTaylorEvent) (hj : j ∈ H k) : Measurable (ρ k j) :=
        periodicTraceCollar_measurable (periodicDyadicScale_pos k) hL
          (floorTaylorCanonicalTraceSets_nonempty K S width base Ω hΩ seed events active k hk j hj)
      let ha := periodicPairedSoftUnionMask_measurable K H ρ A L hρ
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K H ρ (L := L) hA
      let Q := periodicMultiscaleAntiWick (fun k => periodicGaussianWindow (periodicDyadicScale k))
        periodicDyadicBandModes periodicDyadicBand
        (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
        (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) a ha ha₁
      let V := periodicDyadicGaussianIsometry
      ∀ (p : ℕ) (u : PeriodicMeanZeroL2),
        periodicDyadicCoefficientPower p core (V (u - Q u)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ p * (C₀ * Real.exp (-(A * Real.exp (-3))) + C / L ^ m)) ^ 2 *
            periodicDyadicCoefficientPower p univ (V u) ∧
        periodicDyadicCoefficientPower p exterior (V (Q u)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ p * (C₀ * Real.exp (-A) + C / L ^ m)) ^ 2 *
            periodicDyadicCoefficientPower p univ (V u) := by
  obtain ⟨C₀, hC₀, C, hC, hbound⟩ := periodicDyadicCoefficientPower_pairedSoftUnion_regions_le m
  refine ⟨C₀, hC₀, C, hC, ?_⟩
  intro K S width base Ω hΩ seed events active A L hA hL H traces count core exterior ρ a hρ ha ha₁ Q V p u
  have hn := floorTaylorCanonicalTraceSets_nonempty K S width base Ω hΩ seed events active
  have hcount (k : ℤ) (hk : k ∈ K) : ((H k).product (Finset.univ : Finset Bool)).card ≤ count :=
    floorTaylorQueueHull_card_le K (fun k => (base k).map ⟨Sum.inl, Sum.inl_injective⟩)
      (floorTaylorCanonicalTraceTags S width seed) events active k hk
  have hi (z : PeriodicFramePhase) (hz : z ∈ core) (y : PeriodicFramePhase)
      (h₁ : z.1 ≤ y.1 + 1) (h₂ : y.1 ≤ z.1 + 1)
      (hnear : periodicDyadicPhaseDistance z y < L) :
      y.1 ∈ K ∧ ∃ j ∈ H y.1, ∃ b : Bool, ρ y.1 j (y.2.1, if b then -y.2.2 else y.2.2) ≤ 3 * L := by
    have hz' : z ∈ periodicTraceCore K H traces ((1 : ℝ) * L) := by simpa only [one_mul] using hz
    simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using
      periodicDyadicTraceCollar_core_buffer hn hL hz' h₁ h₂ hnear
  have ho (z : PeriodicFramePhase) (hz : z ∈ exterior) (y : PeriodicFramePhase)
      (h₁ : z.1 ≤ y.1 + 1) (h₂ : y.1 ≤ z.1 + 1) (hnear : periodicDyadicPhaseDistance z y < L)
      (hk : y.1 ∈ K) (j : γ ⊕ FloorTaylorEvent) (hj : j ∈ H y.1) (b : Bool) :
      1 * A + Real.log (2 + A * (count : ℝ)) ≤ ρ y.1 j (y.2.1, if b then -y.2.2 else y.2.2) / L := by
    rw [one_mul]
    exact periodicDyadicTraceCollar_exterior_buffer hn hL hz h₁ h₂ hnear hk j hj b
  simpa only [neg_one_mul] using hbound K H ρ (cIn := 3) (cOut := 1) hA hL hcount hρ core exterior
    (measurableSet_periodicTraceCore hn _) (measurableSet_periodicTraceExterior hn _) hi ho p u

end NavierStokes
