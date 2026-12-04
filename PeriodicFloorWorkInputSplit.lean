import PeriodicSecondHeatCausalFloorQueue

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes
namespace RecurrentBlockBandExit
namespace RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent

variable {T ν r s M radius τ : ℝ} {N : ℕ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}

/-- Both chart registries use this common, strictly positive split frontier. -/
noncomputable def FlexibleFloorWorkRegistries.splitLevel
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N) : ℝ :=
  min queue.chart.frontier queue.taylor.frontier / 4

noncomputable def FlexibleFloorWorkRegistries.splitLabels
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N) : Finset OwnershipInputPacketIndex := by
  classical
  exact ownershipRegistryInputLabels queue.chart.packets ∪ ownershipRegistryInputLabels queue.taylor.packets

/-- The side crossings are fixed from the whole finite packet universe,
    independently of the hull, chart, and insertion history. -/
structure FlexibleFloorWorkSplitRegistry (queue : FlexibleFloorWorkRegistries hu r s M radius τ N) where
  records : Register
  records_card : records.card ≤ 2 ^ queue.splitLabels.card
  records_first : ∀ x ∈ records, x.1 ⊆ queue.splitLabels ∧ x.2 ∈ Ioc r s ∧
    hu.ownershipInputClusterPower x.1 x.2 = queue.splitLevel ∧
      ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < queue.splitLevel
  record_of : ∀ P ⊆ queue.splitLabels, ∀ t ∈ Ioc r s,
    hu.ownershipInputClusterPower P r < queue.splitLevel →
      queue.splitLevel ≤ hu.ownershipInputClusterPower P t → ∃ q ∈ Ioc r t, (P, q) ∈ records

noncomputable def FlexibleFloorWorkSplitRegistry.events
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) : Register :=
  floorTaylorQueueEvents queue.splitLabels split.records r queue.splitLevel (fun P => hu.ownershipInputClusterPower P r)

/-- Keep only side records whose every input meets the same physical
    cutoff as the chart event from which the side is selected. -/
noncomputable def FlexibleFloorWorkSplitRegistry.contactEvents
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) : Register := by
  classical
  exact split.events.filter fun x => ∀ j ∈ x.1, (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty

theorem FlexibleFloorWorkSplitRegistry.contactEvent_of_subset
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) {x : FloorTaylorEvent} (hx : x ∈ queue.contactEvents)
    {P : Finset OwnershipInputPacketIndex} (hP : P ⊆ x.1) {v : ℝ} (hevent : (P, v) ∈ split.events) :
    (P, v) ∈ split.contactEvents := by
  classical
  exact Finset.mem_filter.mpr ⟨hevent, fun j hj => (Finset.mem_filter.mp hx).2 j (hP hj)⟩

theorem FlexibleFloorWorkSplitRegistry.contactEvents_frequency_le
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) {x : FloorTaylorEvent} (hx : x ∈ split.contactEvents)
    {n : WaveVector} (hn : n ∈ ownershipInputClusterModes x.1) : frequencyMagnitude n ≤ 4 * M := by
  obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
  exact ownershipInputPacket_frequency_le_of_cutoff_overlap ((Finset.mem_filter.mp hx).2 j hj) hnj

theorem FlexibleFloorWorkRegistries.splitLevel_pos
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N) : 0 < queue.splitLevel := by
  dsimp only [splitLevel]
  exact div_pos (lt_min queue.chart.frontier_pos queue.taylor.frontier_pos) (by norm_num)

theorem FlexibleFloorWorkRegistries.exists_splitRegistry
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N) (hr : 0 ≤ r) (hs : s < T) :
    Nonempty (FlexibleFloorWorkSplitRegistry queue) := by
  obtain ⟨records, hcard, hfirst, hrecord⟩ :=
    hu.exists_finite_input_cluster_crossing_registry (frontier := queue.splitLevel) hr hs queue.splitLabels
  exact ⟨⟨records, hcard, hfirst, hrecord⟩⟩

private theorem floorQueueEvent_power {frontier : ℝ} {labels : Finset OwnershipInputPacketIndex}
    {records : Register} (hrs : r ≤ s)
    (hfirst : ∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧
      hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
        ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier)
    {x : FloorTaylorEvent} (hx : x ∈ floorTaylorQueueEvents labels records r frontier
      (fun P => hu.ownershipInputClusterPower P r)) :
    x.1 ⊆ labels ∧ x.2 ∈ Icc r s ∧ frontier ≤ hu.ownershipInputClusterPower x.1 x.2 := by
  classical
  rcases Finset.mem_union.mp hx with hrecord | hreset
  · have h := hfirst x hrecord
    exact ⟨h.1, ⟨h.2.1.1.le, h.2.1.2⟩, h.2.2.1.ge⟩
  · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hreset
    obtain ⟨hlabels, hpower⟩ := Finset.mem_filter.mp hP
    exact ⟨Finset.mem_powerset.mp hlabels, ⟨le_rfl, hrs⟩, hpower⟩

theorem FlexibleFloorWorkRegistries.contactEvent_power
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N) (hrs : r ≤ s)
    {x : FloorTaylorEvent} (hx : x ∈ queue.contactEvents) :
    x.1 ⊆ queue.splitLabels ∧ x.2 ∈ Icc r s ∧
      min queue.chart.frontier queue.taylor.frontier ≤ hu.ownershipInputClusterPower x.1 x.2 := by
  classical
  have hx' := (Finset.mem_filter.mp hx).1
  rcases Finset.mem_union.mp hx' with hchart | htaylor
  · have h := floorQueueEvent_power hrs queue.chart.records_first hchart
    exact ⟨h.1.trans Finset.subset_union_left, h.2.1, (min_le_left _ _).trans h.2.2⟩
  · have h := floorQueueEvent_power hrs queue.taylor.records_first htaylor
    exact ⟨h.1.trans Finset.subset_union_right, h.2.1, (min_le_right _ _).trans h.2.2⟩

theorem FlexibleFloorWorkRegistries.contactEvent_zero_notMem
    (queue : FlexibleFloorWorkRegistries hu r s M radius τ N)
    {x : FloorTaylorEvent} (hx : x ∈ queue.contactEvents) :
    (0 : WaveVector) ∉ ownershipInputClusterModes x.1 := by
  classical
  intro hzero
  obtain ⟨j, hj, hjzero⟩ := Finset.mem_biUnion.mp hzero
  obtain ⟨n, hn⟩ := (Finset.mem_filter.mp hx).2 j hj
  obtain ⟨hnj, hncut⟩ := Finset.mem_inter.mp hn
  have hnzero := (mem_annularCutoffModes.mp hncut).1
  cases hlabel : j.1 with
  | inl d =>
    have hn' : n = 0 := by simpa only [ownershipInputPacketModes, hlabel, Sum.elim_inl, Finset.mem_singleton] using hnj
    exact hnzero hn'
  | inr d =>
    have hz : (0 : WaveVector) ∈ periodicDyadicBandModes d.1 := by
      simpa only [ownershipInputPacketModes, hlabel, Sum.elim_inr] using hjzero
    exact periodicDyadicBandModes_zero_notMem d.1 hz

set_option maxHeartbeats 3500000 in
/-- Every charged chart input has an earlier, preassigned first hit on
    either the above-floor side or the exact low-frequency side. -/
theorem FlexibleFloorWorkSplitRegistry.resolve
    {queue : FlexibleFloorWorkRegistries hu r s M radius τ N}
    (split : FlexibleFloorWorkSplitRegistry queue) (hr : 0 ≤ r) (hs : s < T)
    {H t : ℝ} (hH : 0 < H) (hM : 0 < M) (ht : t ≤ s)
    {x : FloorTaylorEvent} (hx : x ∈ queue.contactEvents) (hxt : x.2 ∈ Ico r t) :
    ∃ P ⊆ x.1, P.Nonempty ∧ ∃ v ∈ Ico r t, (P, v) ∈ split.events ∧
      (v = r ∨ v ∈ Ioo r x.2) ∧
      (v = r ∨ hu.ownershipInputClusterPower P v = queue.splitLevel ∧
        ∀ z ∈ Ico r v, hu.ownershipInputClusterPower P z < queue.splitLevel) ∧
      (((0 : WaveVector) ∉ ownershipInputClusterModes P ∧
          HeatInputVelocityParent u r v H queue.splitLevel P ∧
          HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (4 * H) (fun y => u (y, z.2)) z.1)
            r v H queue.splitLevel P) ∨
        (∀ n ∈ ownershipInputClusterModes P, H ≤ frequencyMagnitude n) ∧
          HeatInputVelocityParent u r v M queue.splitLevel P) := by
  classical
  have hrs : r ≤ s := hxt.1.trans (hxt.2.le.trans ht)
  have hxpower := queue.contactEvent_power hrs hx
  have hpositive := queue.splitLevel_pos
  have hxzero := queue.contactEvent_zero_notMem hx
  let high := x.1.filter fun j => ∀ n ∈ ownershipInputPacketModes j, H ≤ frequencyMagnitude n
  let low := x.1 \ high
  have hhigh : high ⊆ x.1 := Finset.filter_subset _ _
  have hlow : low ⊆ x.1 := Finset.sdiff_subset
  have hsplit : hu.ownershipInputClusterPower low x.2 + hu.ownershipInputClusterPower high x.2 =
      hu.ownershipInputClusterPower x.1 x.2 := Finset.sum_sdiff hhigh
  have hupper (Q : Finset OwnershipInputPacketIndex) (hQ : Q ⊆ x.1)
      (n : WaveVector) (hn : n ∈ ownershipInputClusterModes Q) : frequencyMagnitude n ≤ 4 * M :=
    queue.contactEvents_frequency_le hx (Finset.mem_biUnion.mpr (by
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
      exact ⟨j, hQ hj, hnj⟩))
  have hcross (Q : Finset OwnershipInputPacketIndex) (hQ : Q ⊆ x.1)
      (hpower : queue.splitLevel < hu.ownershipInputClusterPower Q x.2) (C : ℝ) (hC : 0 < C)
      (hband : ∀ n ∈ ownershipInputClusterModes Q, frequencyMagnitude n ≤ 4 * C) :
      Q.Nonempty ∧ ∃ v ∈ Ico r t, (Q, v) ∈ split.events ∧
        (v = r ∨ v ∈ Ioo r x.2) ∧
        (v = r ∨ hu.ownershipInputClusterPower Q v = queue.splitLevel ∧
          ∀ z ∈ Ico r v, hu.ownershipInputClusterPower Q z < queue.splitLevel) ∧
        HeatInputVelocityParent u r v C queue.splitLevel Q := by
    have hne : Q.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hpower
      exact hpositive.not_gt hpower
    have hlabels : Q ⊆ queue.splitLabels := hQ.trans hxpower.1
    obtain ⟨v, hv, hevent, hwhen, hwhen', hval, hprior⟩ : ∃ v ∈ Ico r t,
        (Q, v) ∈ split.events ∧ (v = r ∨ v ∈ Ioo r x.2) ∧
        (v = r ∨ hu.ownershipInputClusterPower Q v = queue.splitLevel ∧
          ∀ z ∈ Ico r v, hu.ownershipInputClusterPower Q z < queue.splitLevel) ∧
        queue.splitLevel ≤ hu.ownershipInputClusterPower Q v ∧
        ∀ z ∈ Ico r v, hu.ownershipInputClusterPower Q z < hu.ownershipInputClusterPower Q v := by
      by_cases hreset : queue.splitLevel ≤ hu.ownershipInputClusterPower Q r
      · refine ⟨r, ⟨le_rfl, hxt.1.trans_lt hxt.2⟩, ?_, Or.inl rfl, Or.inl rfl, hreset, ?_⟩
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hlabels, hreset⟩, rfl⟩)
        · intro z hz
          exact (hz.1.not_gt hz.2).elim
      · have hneq : x.2 ≠ r := fun he => hreset (by simpa only [he] using hpower.le)
        have hrx : r < x.2 := hxt.1.lt_of_ne (Ne.symm hneq)
        obtain ⟨v, hv, hrecord⟩ := split.record_of Q hlabels x.2 ⟨hrx, hxt.2.le.trans ht⟩
          (lt_of_not_ge hreset) hpower.le
        have hfirst := split.records_first (Q, v) hrecord
        have hvx : v < x.2 := hv.2.lt_of_ne (fun he => (ne_of_lt hpower) (he ▸ hfirst.2.2.1.symm))
        refine ⟨v, ⟨hv.1.le, hvx.trans hxt.2⟩, Finset.mem_union_left _ hrecord,
          Or.inr ⟨hv.1, hvx⟩, Or.inr ⟨hfirst.2.2.1, hfirst.2.2.2⟩, hfirst.2.2.1.ge, ?_⟩
        intro z hz
        exact (hfirst.2.2.2 z hz).trans_eq hfirst.2.2.1.symm
    obtain ⟨w, hw, hsol, hunit, htest, hfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
      hr hv.1 (hv.2.trans (ht.trans_lt hs)) (hpositive.trans_le hval) (mul_pos (by norm_num) hC) Q hband rfl hprior
    exact ⟨hne, v, hv, hevent, hwhen, hwhen', hband,
      hval.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans hv.1, hv.2.trans (ht.trans_lt hs)⟩ Q),
      w, hw, hsol, hunit,
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hval) (by positivity)).trans htest, hfirst⟩
  by_cases hhighPower : 2 * queue.splitLevel ≤ hu.ownershipInputClusterPower high x.2
  · have hstrict : queue.splitLevel < hu.ownershipInputClusterPower high x.2 := by
      linarith only [hpositive, hhighPower]
    obtain ⟨hne, v, hv, hevent, htime, hwhen, htest⟩ := hcross high hhigh hstrict M hM (hupper high hhigh)
    refine ⟨high, hhigh, hne, v, hv, hevent, htime, hwhen, Or.inr ⟨?_, htest⟩⟩
    intro n hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hj).2 n hnj
  · have hlowPower : queue.splitLevel < hu.ownershipInputClusterPower low x.2 := by
      have hmin : 0 < min queue.chart.frontier queue.taylor.frontier := lt_min queue.chart.frontier_pos queue.taylor.frontier_pos
      dsimp only [FlexibleFloorWorkRegistries.splitLevel] at hhighPower ⊢
      linarith only [hsplit, hxpower.2.2, hmin, lt_of_not_ge hhighPower]
    have hlowBand (n : WaveVector) (hn : n ∈ ownershipInputClusterModes low) : frequencyMagnitude n ≤ 4 * H := by
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
      have hnot : ¬ ∀ m ∈ ownershipInputPacketModes j, H ≤ frequencyMagnitude m :=
        fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hlow hj, h⟩)
      push Not at hnot
      obtain ⟨m, hm, hmH⟩ := hnot
      have hmzero : m ≠ 0 := fun he => hxzero (he ▸ Finset.mem_biUnion.mpr ⟨j, hlow hj, hm⟩)
      exact ownershipInputPacket_frequency_le_of_cutoff_overlap
        ⟨m, Finset.mem_inter.mpr ⟨hm, mem_annularCutoffModes.mpr ⟨hmzero, hmH.le⟩⟩⟩ hnj
    obtain ⟨hne, v, hv, hevent, htime, hwhen, htest⟩ := hcross low hlow hlowPower H hH hlowBand
    have hzero : (0 : WaveVector) ∉ ownershipInputClusterModes low := by
      intro hn
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
      exact hxzero (Finset.mem_biUnion.mpr ⟨j, hlow hj, hnj⟩)
    exact ⟨low, hlow, hne, v, hv, hevent, htime, hwhen, Or.inl ⟨hzero, htest,
      htest.lowFrequencyVelocity (hu := hu) hr hv.1 (hv.2.trans (ht.trans_lt hs)) le_rfl hzero⟩⟩

end RegeneratedRetest
end RecurrentBlockBandExit
end NavierStokes
