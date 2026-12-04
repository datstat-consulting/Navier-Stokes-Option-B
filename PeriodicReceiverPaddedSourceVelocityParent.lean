import PeriodicRecurrentRegeneratedRetest

open Set

namespace NavierStokes

/-- A registered source cluster gives a velocity test at its own earlier
    first hit, either inside the physical low chart or on an above-floor band. -/
def SolvesOn.HasRegisteredOneSidedVelocityParent
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (r t gap lower floor cutoff frontier : ℝ)
    (labels : Finset OwnershipInputPacketIndex) (records : Finset FloorTaylorEvent) : Prop :=
  ∃ P ⊆ labels, P.Nonempty ∧ ∃ a ∈ Icc r (t - gap),
    ((a = r ∧ frontier ≤ hu.ownershipInputClusterPower P r) ∨ (P, a) ∈ records) ∧
    (HeatInputVelocityParent
        (fun z => periodicLowFrequencyVelocity (8 * floor) (fun x => u (x, z.2)) z.1)
        r a (2 * floor) frontier P ∨
      (∀ k ∈ ownershipInputClusterModes P, lower ≤ frequencyMagnitude k) ∧
        HeatInputVelocityParent u r a cutoff frontier P)

set_option maxHeartbeats 2200000 in
private theorem SolvesOn.registeredOneSidedVelocityParent_of_cluster
    {T ν r s t gap M H floor frontier : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hs : s < T) (ht : t ≤ s)
    (hgap : 0 < gap) (hM : 0 < M) (hH : 0 < H) (hfloor : 8 * H ≤ floor) (hf : 0 < frontier)
    {N : ℕ} {E : Finset WaveVector} (hE : (0 : WaveVector) ∉ E)
    {labels P : Finset OwnershipInputPacketIndex} {records : Finset FloorTaylorEvent}
    (hrecords : ∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧
      hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
      ∀ v ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 v < frontier)
    (hrecord : ∀ U ⊆ labels, ∀ a ∈ Ioc r s, hu.ownershipInputClusterPower U r < frontier →
      frontier ≤ hu.ownershipInputClusterPower U a → ∃ b ∈ Ioc r a, (U, b) ∈ records)
    (hP : P ⊆ labels)
    (hcontact : ∀ j ∈ P, (ownershipInputPacketModes j ∩
      ((retainedRegistryInputModes N E).filter fun n => M < frequencyMagnitude n)).Nonempty)
    {a : ℝ} (ha : a ∈ Ioc r (t - gap)) (hexcess : 2 * frontier ≤ hu.ownershipInputClusterPower P a) :
    hu.HasRegisteredOneSidedVelocityParent r t gap (16 * H) floor (4 * periodicDyadicScale (N : ℤ))
      frontier labels records := by
  classical
  let upper := 4 * periodicDyadicScale (N : ℤ)
  let high := P.filter fun j => ∀ k ∈ ownershipInputPacketModes j, 16 * H ≤ frequencyMagnitude k
  let low := P \ high
  have hhiP : high ⊆ P := Finset.filter_subset _ _
  have hloP : low ⊆ P := Finset.sdiff_subset
  have haBlock : a ∈ Ioc r s := ⟨ha.1, ha.2.trans ((sub_le_self _ hgap.le).trans ht)⟩
  have hband (k : WaveVector) (hk : k ∈ ownershipInputClusterModes P) :
      M / 4 ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ 4 * upper := by
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨n, hn⟩ := hcontact j hj
    obtain ⟨hnj, hnD⟩ := Finset.mem_inter.mp hn
    obtain ⟨hnret, hnM⟩ := Finset.mem_filter.mp hnD
    exact ⟨quarter_floor_le_frequencyMagnitude_of_high_packet hM.le ⟨n, hnj, hnM⟩ hkj,
      ownershipInputPacket_frequency_le_of_cutoff_overlap
        ⟨n, Finset.mem_inter.mpr ⟨hnj, retainedRegistryInputModes_subset_cutoff N E hE hnret⟩⟩ hkj⟩
  have hvelocity (U : Finset OwnershipInputPacketIndex) (hUP : U ⊆ P)
      (hcharge : frontier ≤ hu.ownershipInputClusterPower U a) (cutoff : ℝ) (hcutoff : 0 < cutoff)
      (hU : ∀ k ∈ ownershipInputClusterModes U, frequencyMagnitude k ≤ 4 * cutoff) :
      U.Nonempty ∧ ∃ b ∈ Icc r (t - gap),
        ((b = r ∧ frontier ≤ hu.ownershipInputClusterPower U r) ∨ (U, b) ∈ records) ∧
          HeatInputVelocityParent u r b cutoff frontier U := by
    have hne : U.Nonempty := by
      by_contra! hempty
      rw [hempty, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hcharge
      exact hf.not_ge hcharge
    obtain ⟨b, hb, hwhen⟩ : ∃ b ∈ Icc r (t - gap),
        (b = r ∧ frontier ≤ hu.ownershipInputClusterPower U r) ∨ (U, b) ∈ records := by
      by_cases hreset : frontier ≤ hu.ownershipInputClusterPower U r
      · exact ⟨r, ⟨le_rfl, ha.1.le.trans ha.2⟩, Or.inl ⟨rfl, hreset⟩⟩
      · obtain ⟨b, hb, hrecord'⟩ := hrecord U (hUP.trans hP) a haBlock (lt_of_not_ge hreset) hcharge
        exact ⟨b, ⟨hb.1.le, hb.2.trans ha.2⟩, Or.inr hrecord'⟩
    have hbT := (hb.2.trans ((sub_le_self _ hgap.le).trans ht)).trans_lt hs
    have hpower : frontier ≤ hu.ownershipInputClusterPower U b := by
      rcases hwhen with ⟨rfl, hp⟩ | hreg
      · exact hp
      · exact (hrecords _ hreg).2.2.1.ge
    have hprior (v : ℝ) (hv : v ∈ Ico r b) : hu.ownershipInputClusterPower U v < hu.ownershipInputClusterPower U b := by
      rcases hwhen with ⟨heq, _⟩ | hreg
      · exact ((heq ▸ hv.2).not_ge hv.1).elim
      · obtain ⟨_, _, hp, hfirst⟩ := hrecords _ hreg
        exact (hfirst v hv).trans_eq hp.symm
    have hcut : 0 < 4 * cutoff := by positivity
    obtain ⟨v, hv, hsol, hunit, hhit, hfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
      hr hb.1 hbT (hf.trans_le hpower) hcut U hU rfl hprior
    exact ⟨hne, b, hb, hwhen, hU, hpower.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans hb.1, hbT⟩ U),
      v, hv, hsol, hunit, (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hpower) hcut.le).trans hhit, hfirst⟩
  by_cases hpower : frontier ≤ hu.ownershipInputClusterPower high a
  · have hupper : ∀ k ∈ ownershipInputClusterModes high, frequencyMagnitude k ≤ 4 * upper := by
      rintro k hk
      obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hk
      exact (hband k (Finset.mem_biUnion.mpr ⟨j, hhiP hj, hn⟩)).2
    obtain ⟨hne, b, hb, hwhen, htest⟩ := hvelocity high hhiP hpower upper
      (mul_pos (by norm_num) (periodicDyadicScale_pos _)) hupper
    refine ⟨high, hhiP.trans hP, hne, b, hb, hwhen, Or.inr ⟨?_, htest⟩⟩
    intro k hk
    obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hk
    exact (Finset.mem_filter.mp hj).2 k hn
  · have hsplit : hu.ownershipInputClusterPower low a + hu.ownershipInputClusterPower high a =
        hu.ownershipInputClusterPower P a := Finset.sum_sdiff hhiP
    have hlow : frontier ≤ hu.ownershipInputClusterPower low a := by
      linarith only [hexcess, hsplit, lt_of_not_ge hpower]
    have hzero : ∀ k ∈ ownershipInputClusterModes P, k ≠ 0 := by
      intro k hk he
      have hlo := (hband k hk).1
      rw [he] at hlo
      exact (show 0 < M / 4 by positivity).not_ge (by simpa [frequencyMagnitude] using hlo)
    have hloBand (k : WaveVector) (hk : k ∈ ownershipInputClusterModes low) :
        frequencyMagnitude k ≤ 4 * (2 * floor) := by
      obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
      have hjlow : ¬ ∀ n ∈ ownershipInputPacketModes j, 16 * H ≤ frequencyMagnitude n := fun h =>
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hloP hj, h⟩)
      push Not at hjlow
      obtain ⟨n, hn, hlow⟩ := hjlow
      have hnzero := hzero n (Finset.mem_biUnion.mpr ⟨j, hloP hj, hn⟩)
      have hcut : (ownershipInputPacketModes j ∩ annularCutoffModes (16 * H)).Nonempty :=
        ⟨n, Finset.mem_inter.mpr ⟨hn, mem_annularCutoffModes.mpr ⟨hnzero, hlow.le⟩⟩⟩
      exact (ownershipInputPacket_frequency_le_of_cutoff_overlap hcut hkj).trans (by linarith only [hfloor])
    have hfloorPos := (show 0 < 8 * H by positivity).trans_le hfloor
    obtain ⟨hne, b, hb, hwhen, htest⟩ := hvelocity low hloP hlow (2 * floor) (by positivity) hloBand
    have hbT := (hb.2.trans ((sub_le_self _ hgap.le).trans ht)).trans_lt hs
    have hlowZero : (0 : WaveVector) ∉ ownershipInputClusterModes low := by
      intro hz
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hz
      exact (hzero 0 (Finset.mem_biUnion.mpr ⟨j, hloP hj, hnj⟩)) rfl
    exact ⟨low, hloP.trans hP, hne, b, hb, hwhen,
      Or.inl (htest.lowFrequencyVelocity (hu := hu) hr hb.1 hbT (le_of_eq (by ring)) hlowZero)⟩

theorem PeriodicRetainedTransitionTest.AboveFloorCrossing.exists_registeredOneSidedVelocityParent
    {T ν r s q M H floor charge : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {N : ℕ} {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ}
    {G : PeriodicRetainedTransitionTest K N E L} {registry : RetainedAboveFloorRegistry hu r s M charge N}
    (h : G.AboveFloorCrossing hu M r q charge registry.bound registry.frontier registry.input_gap
      registry.packets registry.records)
    (hr : 0 ≤ r) (hs : s < T) (hq : q ≤ s) (hM : 0 < M) (hH : 0 < H) (hfloor : 8 * H ≤ floor) :
    ∃ t ∈ Ioo r q, |G.highInputWork hu M r t| = charge ∧
      (∀ v ∈ Ico r t, |G.highInputWork hu M r v| < charge) ∧
      hu.HasRegisteredOneSidedVelocityParent r t registry.input_gap (16 * H) floor
        (4 * periodicDyadicScale (N : ℤ)) registry.frontier (ownershipRegistryInputLabels registry.packets)
        registry.records := by
  obtain ⟨t, ht, hhit, hfirst, _, _, _, P, hP, _, hcontact, ⟨a, ha, hpower⟩, _⟩ := h
  exact ⟨t, ht, hhit, hfirst, hu.registeredOneSidedVelocityParent_of_cluster hr hs (ht.2.le.trans hq)
    registry.input_gap_pos hM hH hfloor registry.frontier_pos G.zeroNotMem registry.records_first
    registry.record_of hP (fun j hj => (hcontact j hj).2) ha hpower⟩

theorem PeriodicRetainedTransitionTest.FloorTransportCrossing.exists_registeredOneSidedVelocityParent
    {T ν r s q M H floor charge : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {N : ℕ} {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ}
    {G : PeriodicRetainedTransitionTest K N E L} {registry : RetainedFloorTransportRegistry hu r s charge N}
    (h : G.FloorTransportCrossing hu M r q charge registry.bound registry.gap registry.frontier
      registry.packets registry.records)
    (hr : 0 ≤ r) (hs : s < T) (hq : q ≤ s) (hM : 0 < M) (hH : 0 < H) (hfloor : 8 * H ≤ floor) :
    ∃ t ∈ Ioo r q, |G.floorTransportResidualWork M u r t| = charge ∧
      (∀ v ∈ Ico r t, |G.floorTransportResidualWork M u r v| < charge) ∧
      hu.HasRegisteredOneSidedVelocityParent r t registry.gap (16 * H) floor
        (4 * periodicDyadicScale (N : ℤ)) registry.frontier (ownershipRegistryInputLabels registry.packets)
        registry.records := by
  obtain ⟨t, ht, hhit, hfirst, _, _, _, _, P, hP, _, hcontact, ⟨a, ha, hpower⟩, _⟩ := h
  simp only [G.floorTransportUnmarkedWork_empty] at hhit hfirst
  exact ⟨t, ht, hhit, hfirst, hu.registeredOneSidedVelocityParent_of_cluster hr hs (ht.2.le.trans hq)
    registry.gap_pos hM hH hfloor registry.frontier_pos G.zeroNotMem registry.records_first
    registry.record_of hP (fun j hj => (hcontact j hj).1) ha (by linarith only [hpower, registry.frontier_pos])⟩

#print axioms PeriodicRetainedTransitionTest.AboveFloorCrossing.exists_registeredOneSidedVelocityParent
#print axioms PeriodicRetainedTransitionTest.FloorTransportCrossing.exists_registeredOneSidedVelocityParent

end NavierStokes
