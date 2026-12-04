import PeriodicReceiverSourceExpansion
import PeriodicAggregateSaturation

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "PacketPoint" => PacketTorus × WaveVector

set_option maxHeartbeats 7000000 in
/-- Retest the original root shells together with all incident bands of the
    admitted lower-side record. The aggregate crossing has a physical payment
    independent of the root scale or yields an unadmitted input of this mask. -/
theorem exists_uniform_sideRecord_totalWork
    {T ν B terminal : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hB : 8 ≤ B) (hterminal : 0 < terminal) (m : ℕ) (hm : 0 < m) :
    ∃ physical > (0 : ℝ), ∀ {r : ℝ}, r ∈ Ico 0 T → ∃ Λ ≥ (1 : ℝ),
      ∀ {s scale floor charge detector testConstant aboveTestConstant b payment : ℝ}
        {seeds : Finset WaveVector}
        {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
        {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
        (ret : RegeneratedRetest regs basePoint), s < T → Λ ≤ scale →
        heatInputFloor scale / 4 ≤ floor → 4 * floor ≤ scale →
        terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun y => u (y, s)) n →
        ∀ {active : Register}, active ⊆ ret.events → ∀ {x : FloorTaylorEvent},
          x ∈ ret.sideRecords → x ∈ (ret.addSourceEvents ret.sideRecords).admittedHeatEvents →
          (∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 8 * floor) →
          ∀ δ > (0 : ℝ),
          let expanded := ret.addSourceEvents ret.sideRecords
          let D := ownershipInputClusterModes x.1
          let K := e.shells ∪ expanded.shells.filter (fun k => ∃ n ∈ D, n ∈ periodicDyadicBandModes k)
          ∃ hD : (0 : WaveVector) ∉ D,
          ∃ q ∈ Ioo r s, RootReceiverPhysicalPayment T ν u r q physical ∨
            ∃ N cut : ℕ, ∃ L : ℝ, ∃ frontier > (0 : ℝ), ∃ labels : Finset OwnershipInputPacketIndex,
            ∃ records : Register,
              let Ereg := expanded.sectionModes ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
              let inputs := retainedRegistryInputModes (cut + 3) Ereg
              ∃ test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L,
                terminal / 64 / 4 / scale ≤ test.runningWork u r q ∧
                (∀ t ∈ Icc r q, scale * (test.maskEnergy u t + ν * test.maskDissipation u r t) ≤ terminal / 4) ∧
                (∀ j ∈ x.1, let f := periodicSolenoidalSectionSignal D hD (ownershipInverseGradientPacket D j)
                  16 * (∑ i : Fin 3, ∫ z, (1 - test.mask z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
                    ∂periodicMultiscaleMeasure) ≤ δ ^ 2) ∧
                EarlierUnadmittedInputEvent labels (bandAdmittedLabels labels K inputs) records
                  (fun P => hu.ownershipInputClusterPower P r) inputs r frontier q ∧
                OneSidedInputVelocityTest labels u r q frontier floor (B * scale)
                  (4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ)) := by
  classical
  letI : DecidableEq (WaveVector ⊕ FloorTaylorEvent) := Classical.decEq _
  letI : DecidableEq ((WaveVector ⊕ FloorTaylorEvent) ⊕ FloorTaylorEvent) := Classical.decEq _
  letI : DecidableEq FloorTaylorEvent := Classical.decEq _
  obtain ⟨C, hC, _, _, hqueue⟩ := hu.exists_totalWork_signedTraceQueue_energy_payment_or_event
    (γ := (WaveVector ⊕ FloorTaylorEvent) ⊕ FloorTaylorEvent) hν hu₀ hmean
  let cap := Real.sqrt terminal
  let level := terminal / 64
  let physical := ν * (level / 4) / (C * (B ^ 2 * Real.sqrt B) * cap)
  have hB₀ : 0 < B := (by norm_num : 0 < (8 : ℝ)).trans_le hB
  have hcap : 0 < cap := Real.sqrt_pos.mpr hterminal
  have hlevel : 0 < level := by dsimp only [level]; positivity
  refine ⟨physical, by dsimp only [physical]; positivity, ?_⟩
  intro r hr
  obtain ⟨Creset, _, htail⟩ := exists_regeneratedHull_reset_tail (hu := hu) hr
  refine ⟨max 1 (Creset / (terminal / 8)), le_max_left _ _, ?_⟩
  intro s scale floor charge detector testConstant aboveTestConstant b payment seeds e regs basePoint
    ret hs hΛ hfloor hfloorUpper hseed active hactive x hx hxAdmitted hupper δ hδ expanded D K
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  have hreset : scale * highVelocityEnergy (fun y => u (y, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8 := by
    refine (htail e.scale_ge_one hfloor).trans ((div_le_iff₀ hscale).mpr ?_)
    simpa only [mul_comm] using
      (div_le_iff₀ (div_pos hterminal (by norm_num))).mp ((le_max_right _ _).trans hΛ)
  have hfreq := (Finset.mem_filter.mp hxAdmitted).2
  have hD : (0 : WaveVector) ∉ D := by
    intro hz
    have hpositive : 0 < heatInputFloor scale := by unfold heatInputFloor; positivity
    exact hpositive.not_ge (by simpa [frequencyMagnitude] using hfreq 0 hz)
  have hroot : e.shells ⊆ expanded.shells := fun k hk =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hk)
  have hK : K ⊆ expanded.shells := Finset.union_subset hroot (Finset.filter_subset _ _)
  have hKupper (k : ℤ) (hk : k ∈ K) : 4 * periodicDyadicScale k ≤ B * scale := by
    rcases Finset.mem_union.mp hk with hk | hk
    · exact ((e.shell_range k).mp hk).2.2
    · obtain ⟨n, hn, hnk⟩ := (Finset.mem_filter.mp hk).2
      have hfreqk := (mem_periodicDyadicBandModes.mp hnk).1.le.trans (hupper n hn)
      calc
        _ ≤ 32 * floor := by linarith only [hfreqk]
        _ ≤ 8 * scale := by linarith only [hfloorUpper]
        _ ≤ _ := mul_le_mul_of_nonneg_right hB hscale.le
  let ε := terminal / (128 * scale)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεgap : scale * ε < terminal / 32 := by
    rw [show scale * ε = terminal / 128 by dsimp only [ε]; field_simp [hscale.ne']]
    linarith only [hterminal]
  obtain ⟨L₀, hL₀, Cdiff, _, Cᵢ, _, Cₒ, _, Cₗ, hCₗ, N, cut, _, _, deficit, hdeficit,
    frontier, hfrontier, _, J, records, _, hrec, hrun⟩ :=
    hqueue hr.1 hrs hs hε m e.scale_ge_one hB₀ hcap hlevel hreset
  obtain ⟨L, hL, hLmin, hsmall⟩ := exists_pairedSoftUnion_registry_budget hm
    (length := s - r) (energy := cellEnergy basePoint u₀) (B := 1) (Cdiff := Cdiff)
    (Cᵢ := Cᵢ) (Cₒ := Cₒ) (Cₗ := Cₗ) (cIn := 3) (cOut := 1) (absorb := L₀)
    (sub_nonneg.mpr hrs.le) (cellEnergy_nonneg basePoint u₀) zero_le_one hCₗ zero_lt_one hscale hεgap
  obtain ⟨τ, hτ, Aenergy, hAenergy, hsmall⟩ := hsmall 0
  let E := expanded.sectionModes
  let Ereg := expanded.receiverSignedSection N
  let inputs := retainedRegistryInputModes (cut + 3) Ereg
  have hEreg₀ := expanded.zero_notMem_receiverSignedSection N
  have hinputs₀ : (0 : WaveVector) ∉ inputs := fun h => hEreg₀ (Finset.mem_filter.mp h).1
  let labels := ownershipRegistryInputLabels J
  let admitted := bandAdmittedLabels labels K inputs
  let extra := insert x ret.events
  let events := floorTaylorQueueEvents admitted (admittedQueueRecords records admitted) r frontier
    (fun P => hu.ownershipInputClusterPower P r) ∪ extra
  let centers := K.image Int.toNat
  let start := insert x active
  let seedTrace (_ : ℤ) (n : WaveVector) : Set PacketPoint := {(torusPoint basePoint, n)}
  let fixed := floorTaylorCanonicalHull centers L expanded.seedBase floorTaylorEventPacketSeed start start
  let fixedTrace := floorTaylorCanonicalTraceSets centers L seedTrace floorTaylorEventPacketSeed
  let base (k : ℤ) : Finset ((WaveVector ⊕ FloorTaylorEvent) ⊕ FloorTaylorEvent) :=
    (fixed k).map ⟨Sum.inl, Sum.inl_injective⟩
  let tags := floorTaylorCanonicalTraceTags (γ := WaveVector ⊕ FloorTaylorEvent) centers L floorTaylorEventPacketSeed
  let Ω := floorTaylorCanonicalTraceSets centers L fixedTrace floorTaylorEventPacketSeed
  let H := floorTaylorQueueHull base tags events
  have hfixed (k : ℤ) (hk : k ∈ K) (j : WaveVector ⊕ FloorTaylorEvent) (hj : j ∈ fixed k) :
      (fixedTrace k j).Nonempty :=
    floorTaylorCanonicalTraceSets_nonempty K centers L expanded.seedBase seedTrace (fun _ _ _ _ => Set.singleton_nonempty _)
      floorTaylorEventPacketSeed start start k hk j hj
  have hΩ (a : Register) (k : ℤ) (hk : k ∈ K) (j : (WaveVector ⊕ FloorTaylorEvent) ⊕ FloorTaylorEvent)
      (hj : j ∈ H a k) : (Ω k j).Nonempty :=
    floorTaylorCanonicalTraceSets_nonempty K centers L fixed fixedTrace hfixed floorTaylorEventPacketSeed
      events a k hk j hj
  let ρ := periodicDyadicTraceCollar (zero_lt_one.trans_le hL) Ω
  have hρ (a : Register) (_ : a ∈ events.powerset) (k : ℤ) (hk : k ∈ K) (j : _) (hj : j ∈ H a k) :
      Measurable (ρ k j) :=
    periodicTraceCollar_measurable (periodicDyadicScale_pos k) (zero_lt_one.trans_le hL) (hΩ a k hk j hj)
  let marked (a : Register) := floorTaylorQueueMarks a ∩ admitted
  have hsourceCover (a : Register) (ha : a ∈ events.powerset) (j : OwnershipInputPacketIndex)
      (hj : j ∈ marked a) (n : WaveVector) (hn : n ∈ inputs ∩ ownershipInputPacketModes j)
      (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ K ∧ (H a k).Nonempty :=
    floorTaylorCanonicalHull_covers_selected_input_bands K L fixed events a (Finset.mem_powerset.mp ha)
      inputs hinputs₀ (marked a) Finset.inter_subset_left
      (fun j hj => (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2) j hj n hn k hk
  have hsideCover (j : OwnershipInputPacketIndex) (hj : j ∈ x.1) (n : WaveVector)
      (hn : n ∈ D ∩ ownershipInputPacketModes j) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ K := by
    obtain ⟨hnD, hnPacket⟩ := Finset.mem_inter.mp hn
    have hkeep := (ret.addSourceEvents_band_has_trace ret.sideRecords hx hfreq (Finset.mem_insert_self x active)
      hj hnPacket (fun heq => hD (heq ▸ hnD)) hk).1
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkeep, n, hnD, hk⟩)
  have hreceiverCover (a : Register) (_ : a ∈ events.powerset) (j : OwnershipInputPacketIndex)
      (hj : j ∈ x.1) (n : WaveVector) (hn : n ∈ D ∩ ownershipInputPacketModes j)
      (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ K ∧ (H a k).Nonempty := by
    have hxmark : x.1 ⊆ floorTaylorQueueMarks start := fun j hj =>
      Finset.mem_biUnion.mpr ⟨x, Finset.mem_insert_self _ _, hj⟩
    obtain ⟨hkK, j', hj'⟩ := floorTaylorCanonicalHull_covers_selected_input_bands K L expanded.seedBase start start
      Finset.Subset.rfl D hD x.1 hxmark hsideCover j hj n hn k hk
    exact ⟨hkK, ⟨Sum.inl j', Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j', hj', rfl⟩)⟩⟩
  obtain ⟨Asource, hAsource, hsource⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets
    events.powerset K Ereg inputs hEreg₀ (Finset.filter_subset _ _) H marked ρ L hρ hsourceCover hdeficit
  obtain ⟨Areceiver, _, hreceiver⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets
    events.powerset K D D hD Finset.Subset.rfl H (fun _ => x.1) ρ L hρ hreceiverCover hδ
  let cover := K.filter fun k => (expanded.seedBase k).Nonempty
  have hseedCover (n : WaveVector) (hn : n ∈ seeds) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ cover :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (e.seed_shells n hn k hk), n, Finset.mem_filter.mpr ⟨hn, hk⟩⟩
  have hbaseNonempty (k : ℤ) (hk : k ∈ cover) : (H ∅ k).Nonempty := by
    obtain ⟨n, hn⟩ := (Finset.mem_filter.mp hk).2
    have htag : Sum.inl n ∈ fixed k := Finset.mem_union_left _ (Finset.mem_map.mpr ⟨n, hn, rfl⟩)
    exact ⟨Sum.inl (Sum.inl n), Finset.mem_union_left _ (Finset.mem_map.mpr ⟨Sum.inl n, htag, rfl⟩)⟩
  have hreg := hu.smoothPeriodicSolenoidal_slice (show s ∈ Ico 0 T from ⟨hr.1.trans hrs.le, hs⟩)
  have hseedE : seeds ⊆ E := e.seeds_in_section.trans
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  obtain ⟨Aseed, _, hkeep⟩ := exists_pairedSoftUnion_retains_terminal_fourier_support_on_cover
    hreg.1.continuous hreg.2.1 seeds (fun h => expanded.zero_notMem_sectionModes (hseedE h))
    hscale hterminal hseed cover hseedCover (H ∅) ρ L
    (fun k hk => hρ ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _)) k (Finset.mem_filter.mp hk).1) hbaseNonempty
  let A := max (max Aseed Aenergy) (max Asource Areceiver)
  have hA : 0 ≤ A := hAsource.trans ((le_max_left _ _).trans (le_max_right _ _))
  let error := ((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy basePoint u₀ / 2) +
    (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-3))) + Cₒ * Real.exp (-A) + Cₗ / L ^ m) + ε
  let budget := terminal / 8 + 2 * (scale * error + level)
  have hsmall' : scale * (error + ∑ _ ∈ periodicTransitionLabels L 0, τ) < terminal / 32 := by
    simpa only [error, mul_one, one_mul] using hsmall A ((le_max_right _ _).trans (le_max_left _ _))
  have herr := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hτ.le)) hscale.le).trans_lt hsmall'
  have hbudget : budget < terminal / 4 := by dsimp only [budget, level]; linarith only [herr, hterminal]
  have hcapBudget : budget ≤ cap ^ 2 := by
    rw [Real.sq_sqrt hterminal.le]
    exact hbudget.le.trans (by linarith only [hterminal])
  have hstartExtra : start ⊆ extra := Finset.insert_subset (Finset.mem_insert_self _ _)
    (hactive.trans (Finset.subset_insert _ _))
  have hstart : start ⊆ events := hstartExtra.trans Finset.subset_union_right
  let keep (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (_ : ℝ) :=
    ∀ j ∈ x.1, let f := periodicSolenoidalSectionSignal D hD (ownershipInverseGradientPacket D j)
      16 * (∑ i : Fin 3, ∫ z, (1 - test.mask z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
        ∂periodicMultiscaleMeasure) ≤ δ ^ 2
  have hρeq : ρ = periodicDyadicTraceCollar (zero_lt_one.trans_le (hL₀.trans hLmin)) Ω := rfl
  rcases hrun admitted (Finset.filter_subset _ _) extra K (fun k hk => expanded.shell_scale_ge (hK hk))
    hKupper E expanded.zero_notMem_sectionModes expanded.sectionModes_reflect
    (fun k hk => expanded.band_subset_sectionModes k (hK hk)) base tags Ω hΩ A L hA hLmin basePoint hEreg₀
    (fun a ha j hj hadm => hsource A ((le_max_left _ _).trans (le_max_right _ _)) a
      (Finset.mem_powerset.mpr ha) j (Finset.mem_inter.mpr ⟨hj, hadm⟩)) keep
    (fun a ha test q hq hmask _ _ => Or.inl (by
      intro j hj
      dsimp only [keep]
      rw [hmask, ← hρeq]
      exact hreceiver A ((le_max_right _ _).trans (le_max_right _ _)) a (Finset.mem_powerset.mpr ha) j hj))
    hcapBudget start hstart with hcross | ⟨final, hfinal, _, hupper, _, _⟩
  · obtain ⟨q, hq, hpay | ⟨test, hwork, _, hprefix, htest, hearly⟩⟩ := hcross
    · exact ⟨hD, q, hq, Or.inl ⟨r, q, le_rfl, hq.1, le_rfl, hpay⟩⟩
    · have hadmission : bandAdmittedLabels labels e.shells inputs ⊆ admitted := by
        intro j hj
        obtain ⟨hlabel, hbands⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hlabel, fun n hn k hk => Finset.mem_union_left _ (hbands n hn k hk)⟩
      have hrootExit : EarlierUnadmittedInputEvent labels (bandAdmittedLabels labels e.shells inputs)
          records (fun P => hu.ownershipInputClusterPower P r) inputs r frontier q := by
        obtain ⟨P, hP, hne, hcontact, hrecord, hnot⟩ := hearly
        exact ⟨P, hP, hne, hcontact, hrecord, fun j hj hroot => hnot j hj (hadmission hroot)⟩
      have hvelocity := hu.exists_oneSided_velocity_test_of_band_exit hr.1 hq.1 (hq.2.trans hs) hfrontier
        (mul_pos (by norm_num) (periodicDyadicScale_pos ((cut + 3 : ℕ) : ℤ)))
        (retainedRegistryInputModes_subset_cutoff (cut + 3) Ereg hEreg₀)
        (fun y hy => (hrec y hy).2.2.1) (hrootExit.outside_root_band e.shell_range)
      exact ⟨hD, q, hq, Or.inr ⟨N, cut, L, frontier, hfrontier, labels, records, test,
        hwork, fun t ht => (hprefix t ht).trans hbudget.le, htest, hearly, hvelocity⟩⟩
  · have hlower := hkeep K (Finset.filter_subset _ _) (H final)
      (fun k _ => floorTaylorQueueHull_mono base tags events (Finset.empty_subset _) k)
      (fun k hk => hρ final (Finset.mem_powerset.mpr hfinal) k hk)
      A ((le_max_left _ _).trans (le_max_left _ _)) E hseedE expanded.zero_notMem_sectionModes
    exact (hbudget.not_ge (hlower.trans hupper)).elim

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
