import PeriodicAffineTwoSidedInputSupport
import PeriodicBalancedShortInputActivity
import PeriodicUnifiedSourceCoverage
import PeriodicAffineLocalClusterFirstHit

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical Topology

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9500000 in
/-- The annular source left on a short physical prefix can be registered
    at a fixed multiple of the chart scale. Both input choices preserve
    the actual upper cutoff and a fixed fraction of the lower cutoff. -/
theorem SolvesOn.exists_balanced_annularSource_strictParentRegistry
    {T ν reset charge bound duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hreset : reset ∈ Ico 0 T)
    (hcharge : 0 < charge) (hbound : 0 < bound) (hduration : 0 < duration) :
    let d := charge / (4 * bound)
    let frontier := d / (2 * Real.sqrt duration)
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ rootScale, ∀ horizon < T,
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      SupportedPhysicalL2SourceCoverage hu horizon charge bound J ∧
      (∀ x ∈ events, reset < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor rootScale ≤ frequencyMagnitude n) ∧
    ∀ {start finish current M R : ℝ}, reset ≤ start → start < finish → finish ≤ current → finish ≤ horizon →
      (scale : ℝ) ^ 2 * (finish - start) ≤ duration → 1 ≤ M → 1 ≤ R →
      RecurrentBlockBandExit.heatInputFloor rootScale ≤ M / 16 →
      ∀ (O : Finset WaveVector), (∀ n ∈ O, M ≤ frequencyMagnitude n) → O ⊆ annularCutoffModes R →
      ∀ (G : ℝ → PhysicalPeriodicSource) (hG : MemLp G 2 (ownershipTimeMeasure start finish)),
      ‖hG.toLp G‖ ≤ bound →
      (∀ t ∈ Ioc start finish, ∀ i ∉ periodicCoreSourcePairs O, physicalPeriodicSourceBasis.repr (G t) i = 0) →
      charge ≤ |∫ t in Ioc start finish, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ x ∈ events, AffineStrictParentAtLevel hu reset finish ((scale : ℝ) * frontier) x ∧
        HeatInputVelocityParent u reset x.2 R ((scale : ℝ) * frontier) x.1 ∧
        (∀ n ∈ ownershipInputClusterModes x.1, M / 16 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R) ∧
        RegisteredWindowParentWitness (reset := reset) (rootScale := rootScale)
          (d := d) (level := (scale : ℝ) * frontier) hu J events current x := by
  classical
  intro d frontier
  have hd : 0 < d := div_pos hcharge (by positivity)
  have hfrontier : 0 < frontier := by dsimp only [frontier]; positivity
  let resetPower := cellIntegral 0 (gradientSquared (fun x => u (x, reset)))
  let Λ := max 1 ((resetPower + 1) / frontier)
  have hΛ : 1 ≤ Λ := le_max_left _ _
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale rootScale horizon hhorizon
  have hscale₀ : 0 < (scale : ℝ) := zero_lt_one.trans_le (hΛ.trans hscale)
  let level := (scale : ℝ) * frontier
  have hlevel : 0 < level := mul_pos hscale₀ hfrontier
  have hresetLevel : resetPower < level := by
    have hΛ' : (resetPower + 1) / frontier ≤ (scale : ℝ) := (le_max_right _ _).trans hscale
    exact (lt_add_one resetPower).trans_le ((div_le_iff₀ hfrontier).mp hΛ')
  obtain ⟨J, _, hsource⟩ := hu.exists_unifiedPhysicalSourceCoverage hhorizon hcharge hbound
  let U := ownershipRegistryInputLabels J
  obtain ⟨records, _, hrecords, hfind⟩ := hu.exists_finite_input_cluster_crossing_registry
    (frontier := level) hreset.1 hhorizon U
  let floor := RecurrentBlockBandExit.heatInputFloor rootScale
  let events := records.filter (fun x => ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n)
  have hevents (x : FloorTaylorEvent) (hx : x ∈ events) : reset < x.2 ∧
      ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n :=
    ⟨(hrecords x (Finset.mem_filter.mp hx).1).2.1.1, (Finset.mem_filter.mp hx).2⟩
  refine ⟨J, events, hsource, hevents, ?_⟩
  intro start finish current M R hstart hfinish hcurrent hHorizon hwindow hM hR hFloor O hlo hhi G hG hnorm hsupport hwork
  have hs : 0 ≤ start := hreset.1.trans hstart
  have hbT : finish < T := hHorizon.trans_lt hhorizon
  obtain ⟨packets, hlabels, hmass⟩ := hsource hs hfinish hHorizon O G hG hnorm hsupport hwork
  have hFirst (j : OwnershipInteractionPacketIndex) (hj : j ∈ packets) :
      ownershipInputPacketAboveFloor floor j.2.1 := by
    have hp := ownershipInputPacketAboveFloor_of_core_contact (zero_lt_one.trans_le hM) O hlo j.2.1 (hlabels j hj).2.1
    exact fun n hn => hFloor.trans (hp n hn)
  obtain ⟨second, w, hw, hwlevel⟩ :=
    hu.exists_balanced_activity_of_short_bundle hd hduration hscale₀ hs hfinish hbT hwindow packets hmass
  let H := packets.image (fun j => if second then j.2.2 else j.2.1)
  have hHU : H ⊆ U := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    have hzJ := (hlabels z hz).1
    cases second
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hzJ)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hzJ)
  have hAnnular (n : WaveVector) (hn : n ∈ ownershipInputClusterModes H) :
      M / 16 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R :=
    ownershipInputClusterModes_annular_of_bounded_bundle (zero_lt_one.trans_le hM) hlo hhi (Subset.rfl : packets ⊆ packets)
      (fun j hj => (hlabels j hj).2) second n hn
  have hHreset : hu.ownershipInputClusterPower H reset < level :=
    (hu.ownershipInputClusterPower_le_gradientSquared hreset H 0).trans_lt hresetLevel
  have hwEarlier : w ∈ Ioo reset finish := ⟨hstart.trans_lt hw.1, hw.2⟩
  obtain ⟨v, hv, hx, hstrict, hParent⟩ := hu.localAnnular_strictParent_of_recorded_activity
    hreset.1 hhorizon hlevel hR hFloor U H hHU records hrecords hfind hHorizon hwEarlier hHreset hwlevel hAnnular
  refine ⟨(H, v), hx, hstrict, hParent, hAnnular, ?_⟩
  exact ⟨⟨hv.1.le, (hv.2.trans_lt hw.2).trans_le hcurrent⟩, start, finish, hstart, hfinish, hcurrent,
    packets, fun j hj => (hlabels j hj).1, fun j hj => Or.inl (hFirst j hj), hmass,
    second, packets, Subset.rfl, (by nlinarith [sq_nonneg d]), hx, rfl, hstrict⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8500000 in
theorem SolvesOn.exists_scaled_annularSource_strictParentRegistry
    {T ν reset charge bound duration ratio : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hreset : reset ∈ Ico 0 T)
    (hcharge : 0 < charge) (hbound : 0 < bound) (hduration : 0 < duration) (hratio : 0 ≤ ratio) :
    let d := charge / (4 * bound)
    ∃ frontier > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
    ∀ rootScale > (0 : ℝ), rootScale ≤ ratio * (scale : ℝ) → ∀ horizon < T,
    ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      SupportedPhysicalL2SourceCoverage hu horizon charge bound J ∧
      (∀ x ∈ events, reset < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor rootScale ≤ frequencyMagnitude n) ∧
    ∀ {start finish current M R : ℝ}, reset ≤ start → start < finish → finish ≤ current → finish ≤ horizon →
      (scale : ℝ) ^ 2 * (finish - start) ≤ duration → 1 ≤ M → 1 ≤ R →
      RecurrentBlockBandExit.heatInputFloor rootScale ≤ M / 16 →
      ∀ (O : Finset WaveVector), (∀ n ∈ O, M ≤ frequencyMagnitude n) → O ⊆ annularCutoffModes R →
      ∀ (G : ℝ → PhysicalPeriodicSource) (hG : MemLp G 2 (ownershipTimeMeasure start finish)),
      ‖hG.toLp G‖ ≤ bound →
      (∀ t ∈ Ioc start finish, ∀ i ∉ periodicCoreSourcePairs O, physicalPeriodicSourceBasis.repr (G t) i = 0) →
      charge ≤ |∫ t in Ioc start finish, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ x ∈ events, AffineStrictParentAtLevel hu reset finish ((scale : ℝ) * frontier) x ∧
        HeatInputVelocityParent u reset x.2 R ((scale : ℝ) * frontier) x.1 ∧
        (∀ n ∈ ownershipInputClusterModes x.1, M / 16 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R) ∧
        RegisteredWindowParentWitness (reset := reset) (rootScale := rootScale)
          (d := d) (level := (scale : ℝ) * frontier) hu J events current x := by
  intro d
  let frontier := d / (2 * Real.sqrt duration)
  have hfrontier : 0 < frontier := by dsimp only [frontier, d]; positivity
  obtain ⟨Λ, hΛ, hrun⟩ := hu.exists_balanced_annularSource_strictParentRegistry hreset hcharge hbound hduration
  exact ⟨frontier, hfrontier, Λ, hΛ, fun scale hscale rootScale _ _ horizon hhorizon =>
    hrun scale hscale rootScale horizon hhorizon⟩

#print axioms SolvesOn.exists_balanced_annularSource_strictParentRegistry
#print axioms SolvesOn.exists_scaled_annularSource_strictParentRegistry

end NavierStokes
