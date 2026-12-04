import PeriodicFiniteRegistrySource

/-!
# Finite first-crossing records for the recurrent input clusters

A fixed spatial packet list yields a finite list of possible input clusters.
At a common positive frontier each cluster has at most one first hit after
the reset. The retained mixed tests give the same frontier lower bound
even when their ownership intervals or static hulls change.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

/-- Both input slots of the chosen finite spatial packet list. -/
noncomputable def ownershipRegistryInputLabels (J : Finset OwnershipSpatialSourceIndex) : Finset OwnershipInputPacketIndex := by
  classical
  exact J.image Prod.fst ∪ J.image Prod.snd

/-- Every below-frontier cluster in a finite packet list has at most one
    first-hit record. Any later observation above the frontier identifies
    a record at or before that observation. -/
theorem SolvesOn.exists_finite_input_cluster_crossing_registry {T ν r s frontier : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hs : s < T) (U : Finset OwnershipInputPacketIndex) :
    ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
      (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
        ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
      ∀ P ⊆ U, ∀ t ∈ Ioc r s,
        hu.ownershipInputClusterPower P r < frontier → frontier ≤ hu.ownershipInputClusterPower P t →
        ∃ q ∈ Ioc r t, (P, q) ∈ records := by
  classical
  let candidates := U.powerset.filter (fun P => hu.ownershipInputClusterPower P r < frontier ∧
    ∃ t ∈ Ioc r s, frontier ≤ hu.ownershipInputClusterPower P t)
  have hfirst (P : candidates) : ∃ q ∈ Ioc r s, hu.ownershipInputClusterPower P q = frontier ∧
      ∀ t ∈ Ico r q, hu.ownershipInputClusterPower P t < frontier := by
    obtain ⟨hreset, t, ht, hhit⟩ := (Finset.mem_filter.mp P.2).2
    have hcont := (hu.continuousOn_ownershipInputClusterPower hs P).mono (Icc_subset_Icc hr ht.2)
    obtain ⟨q, hq, hqeq, hearly⟩ := exists_first_crossing ht.1.le hcont hreset hhit
    exact ⟨q, ⟨hq.1, hq.2.trans ht.2⟩, hqeq, hearly⟩
  choose hit htime hvalue hearly using hfirst
  let records := candidates.attach.image (fun P => (P.1, hit P))
  refine ⟨records, ?_, ?_, ?_⟩
  · calc
      _ ≤ candidates.attach.card := Finset.card_image_le
      _ = candidates.card := by simp
      _ ≤ U.powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = _ := Finset.card_powerset _
  · intro x hx
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp P.2).1, htime P, hvalue P, hearly P⟩
  · intro P hPU t ht hreset hhit
    let x : candidates := ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hPU, hreset, t, ht, hhit⟩⟩
    have hqt : hit x ≤ t := le_of_not_gt fun h => (hearly x t ⟨ht.1.le, h⟩).not_ge hhit
    exact ⟨hit x, ⟨(htime x).1, hqt⟩, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- Fix the finite input-crossing records before looking at a charged
    bundle in the common spatial list. -/
theorem SolvesOn.exists_registry_input_crossing_records_with_gap {T ν r s minimumCharge M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (hM : 0 < M)
    (J : Finset OwnershipSpatialSourceIndex) :
    ∃ gap > (0 : ℝ), ∃ frontier > (0 : ℝ), let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (D : Finset WaveVector) {q b : ℝ}, q ∈ Ioc r s → minimumCharge ≤ b →
        ∀ Q : Finset OwnershipInteractionPacketIndex,
          (∀ z ∈ Q, z.2 ∈ J ∧ (ownershipInputPacketModes z.2.1 ∩ D).Nonempty ∧
            (ownershipInputPacketModes z.2.2 ∩ D).Nonempty) →
          (b / (2 * M * Real.sqrt (q - r))) ^ 2 ≤
            ∑ z ∈ Q, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 →
          ∃ P ⊆ U, (∀ z ∈ P, (ownershipInputPacketModes z ∩ D).Nonempty) ∧
            (r ≤ q - gap ∧ frontier ≤ hu.ownershipInputClusterPower P r ∨
              ∃ t ∈ Ioc r (q - gap), (P, t) ∈ records) := by
  classical
  let U := ownershipRegistryInputLabels J
  let d := minimumCharge / (2 * M * Real.sqrt (s - r))
  let frontier := d / (4 * Real.sqrt (s - r))
  have hlen := Real.sqrt_pos.mpr (sub_pos.mpr hrs)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hfrontier : 0 < frontier := by dsimp only [frontier]; positivity
  obtain ⟨records, hcard, hrecord, hfind⟩ := hu.exists_finite_input_cluster_crossing_registry (frontier := frontier) hr hs U
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr))
  let C := max 1 C₀
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let gap := d ^ 2 / (4 * C ^ 2)
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  have hcap (t : ℝ) (ht : t ∈ Icc r s) : cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ C := by
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have hreg : physicalTime 1 0 t ∈ Ico 0 T := by
      rw [hclock]
      exact ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
    have hnorm := hC₀ t ht
    rw [normalizedFourierSourceAt, dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, hclock] at hnorm
    exact hnorm.trans (le_max_right _ _)
  refine ⟨gap, hgap, frontier, hfrontier, records, hcard, hrecord, ?_⟩
  intro D q b hq hbmin Q hQ hmass
  let P := (Q.image fun z => z.2.1) ∪ (Q.image fun z => z.2.2)
  have hin (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) : z.2.1 ∈ P ∧ z.2.2 ∈ P :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)⟩
  have hP (z : OwnershipInputPacketIndex) (hz : z ∈ P) :
      z ∈ U ∧ (ownershipInputPacketModes z ∩ D).Nonempty := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hQ w hw).1), (hQ w hw).2.1⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hQ w hw).1), (hQ w hw).2.2⟩
  have hqRoot := Real.sqrt_pos.mpr (sub_pos.mpr hq.1)
  have hden := Real.sqrt_le_sqrt (sub_le_sub_right hq.2 r)
  have hdq : d ≤ b / (2 * M * Real.sqrt (q - r)) := by
    dsimp only [d]
    exact (div_le_div_of_nonneg_left hmin.le (by positivity)
      (mul_le_mul_of_nonneg_left hden (by positivity))).trans (div_le_div_of_nonneg_right hbmin (by positivity))
  have hmass' := (pow_le_pow_left₀ hd.le hdq 2).trans hmass
  have hcapq (t : ℝ) (ht : t ∈ Icc r q) := hcap t ⟨ht.1, ht.2.trans hq.2⟩
  obtain ⟨t, ht, hhit⟩ := hu.exists_earlier_ownership_input_cluster hr hq.1 (hq.2.trans_lt hs) hd hC Q P hin hcapq hmass'
  have htq : t ≤ q := ht.2.trans (sub_le_self _ hgap.le)
  have hlevel : frontier ≤ hu.ownershipInputClusterPower P t :=
    (div_le_div_of_nonneg_left hd.le (by positivity) (mul_le_mul_of_nonneg_left hden (by norm_num))).trans hhit
  have hPU : P ⊆ U := fun z hz => (hP z hz).1
  refine ⟨P, hPU, fun z hz => (hP z hz).2, ?_⟩
  by_cases hreset : hu.ownershipInputClusterPower P r < frontier
  · obtain ⟨q', hq', hq'record⟩ := hfind P hPU t ⟨ht.1, htq.trans hq.2⟩ hreset hlevel
    exact Or.inr ⟨q', ⟨hq'.1, hq'.2.trans ht.2⟩, hq'record⟩
  · exact Or.inl ⟨ht.1.le.trans ht.2, le_of_not_gt hreset⟩

/-- A bundle detected in the fixed spatial list supplies a cluster at
    reset or a registered crossing strictly before the detection. -/
theorem SolvesOn.exists_registry_input_crossing_records_of_spatial_packets {T ν r s minimumCharge M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (hM : 0 < M)
    (J : Finset OwnershipSpatialSourceIndex) :
    ∃ frontier > (0 : ℝ), let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (D : Finset WaveVector) {q b : ℝ}, q ∈ Ioc r s → minimumCharge ≤ b →
        ∀ Q : Finset OwnershipInteractionPacketIndex,
          (∀ z ∈ Q, z.2 ∈ J ∧ (ownershipInputPacketModes z.2.1 ∩ D).Nonempty ∧
            (ownershipInputPacketModes z.2.2 ∩ D).Nonempty) →
          (b / (2 * M * Real.sqrt (q - r))) ^ 2 ≤
            ∑ z ∈ Q, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 →
          ∃ P ⊆ U, (∀ z ∈ P, (ownershipInputPacketModes z ∩ D).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  obtain ⟨gap, hgap, frontier, hfrontier, records, hcard, hrec, hfind⟩ :=
    hu.exists_registry_input_crossing_records_with_gap hr hrs hs hmin hM J
  refine ⟨frontier, hfrontier, records, hcard, hrec, ?_⟩
  intro D q b hq hb Q hQ hmass
  obtain ⟨P, hP, hcontact, ⟨_, hreset⟩ | ⟨t, ht, hrecord⟩⟩ := hfind D hq hb Q hQ hmass
  · exact ⟨P, hP, hcontact, Or.inl hreset⟩
  · exact ⟨P, hP, hcontact, Or.inr ⟨t, ⟨ht.1, ht.2.trans_lt (sub_lt_self _ hgap)⟩, hrecord⟩⟩

set_option maxHeartbeats 1250000 in
/-- A regular block and a minimum charge fix a finite list of candidate
    first crossings before the mixed test or hull is chosen. A charged
    retained test either starts with its input cluster above the common
    frontier or identifies a first crossing from that list strictly before
    the test ends. -/
theorem SolvesOn.exists_lowMixedRegistry_input_crossing_registry {T ν r s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (N : ℕ) :
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (K : Finset ℤ) (S : Finset ℕ), (∀ k ∈ S, k < N) →
        ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
        (∀ k l m, Measurable (w k l m)) → (∀ k l m z, ‖w k l m z‖ ≤ 1) →
        ∀ {q b : ℝ}, q ∈ Ioc r s → minimumCharge ≤ b →
        let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
        let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
        let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
        let work (t : ℝ) := (periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) w).re
        b ≤ |∫ t in r..q, work t| →
        ∃ P ⊆ U, (∀ z ∈ P, (ownershipInputPacketModes z ∩ retainedRegistryInputModes N E).Nonempty) ∧
          (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  obtain ⟨M, hM, J, hpackets⟩ := hu.exists_lowMixedRegistry_spatial_packet_registry hν hs hmin N
  obtain ⟨frontier, hfrontier, records, hcard, hrecord, hfind⟩ :=
    hu.exists_registry_input_crossing_records_of_spatial_packets hr hrs hs hmin hM J
  refine ⟨frontier, hfrontier, J, records, hcard, hrecord, ?_⟩
  intro K S hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁ q b hq hbmin c f v work hcharge
  obtain ⟨Q, hQ, hmass⟩ := hpackets K S hN E hE₀ hK hS a ha ha₁ haK second w hw hw₁ hr hq hbmin hcharge
  exact hfind (retainedRegistryInputModes N E) hq hbmin Q hQ hmass

set_option maxHeartbeats 1250000 in
/-- An excess over the static energy error and registry tolerances selects
    an actual transition cell and an input cluster. If that cluster starts
    below the common frontier, its earlier hit belongs to the fixed record
    list. Both lists are chosen before the hull and cell tests. -/
theorem SolvesOn.exists_lowMixedRegistry_energy_excess_crossing_registry {T ν r s minimumCharge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (N : ℕ) :
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (K : Finset ℤ) (S : Finset ℕ), (∀ k ∈ S, k < N) →
        ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, periodicDyadicBandModes (k : ℤ) ⊆ E) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ {L energy error : ℝ}, 0 ≤ L →
        ∀ (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior),
        let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
        let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
        let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
        let labels := periodicTransitionLabels L N
        let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
        ∀ τ : Bool × (WaveVector × WaveVector × WaveVector) → ℝ, (∀ i ∈ labels, minimumCharge ≤ τ i) →
        energy + (∫ t in r..s, periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior) ≤ error →
        error + (∑ i ∈ labels, τ i) < energy →
        ∃ i ∈ labels, ∃ q ∈ Ioo r s, |run i q| = τ i ∧ (∀ j ∈ labels, ∀ t ∈ Ico r q, |run j t| < τ j) ∧
          ∃ P ⊆ U, (∀ z ∈ P, (ownershipInputPacketModes z ∩ retainedRegistryInputModes N E).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  obtain ⟨frontier, hfrontier, J, records, hcard, hrecord, hinput⟩ :=
    hu.exists_lowMixedRegistry_input_crossing_registry hν hr hrs hs hmin N
  refine ⟨frontier, hfrontier, J, records, hcard, hrecord, ?_⟩
  intro K S hN E hE₀ hK hS a ha ha₁ haK L energy error hL core exterior hcore hexterior c f v labels run τ hτ henergy hgap
  let work := ∫ t in r..s, periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior
  have hsign : (∑ i ∈ labels, τ i) < -work := by linarith only [henergy, hgap]
  have hexcess := hsign.trans_le (neg_le_abs work)
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r s) :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hf := continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc
  obtain ⟨i, hi, q, hq, hhit, hfirst⟩ := exists_first_periodicTransitionCell_crossing hrs.le hL S N
    (fun k hk => (hN k hk).le) f v hf hv core exterior hcore hexterior τ (fun i hi => hmin.trans_le (hτ i hi)) hexcess
  refine ⟨i, hi, q, hq, hhit, hfirst, ?_⟩
  let cell := periodicTransitionCell L core exterior hcore hexterior i
  exact hinput K S hN E hE₀ hK hS a ha ha₁ haK i.1 (fun k l m => (cell k l m).indicator (fun _ => 1))
    (fun k l m => measurable_const.indicator (measurableSet_periodicTransitionCell L core exterior hcore hexterior i k l m))
    (fun k l m z => by
      classical
      change ‖(cell k l m).indicator (fun _ => (1 : ℂ)) z‖ ≤ 1
      rw [Set.indicator_apply]
      split <;> simp)
    ⟨hq.1, hq.2.le⟩ (hτ i hi) hhit.ge

end NavierStokes
