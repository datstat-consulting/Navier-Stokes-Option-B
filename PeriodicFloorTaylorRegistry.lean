import PeriodicFloorTaylorSource
import PeriodicMarkedSourceRegistry

/-!
# Input records for the floor Taylor remainder

A regular stage fixes the spatial packet families and their input
crossings before a particular chart cutoff or hull is chosen.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

/-- The signed physical Taylor work through the detecting endpoint. -/
noncomputable def periodicFloorTaylorRunningWork
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (u : Velocity) (center : ℝ → Space) (χ : ℝ × Space → ℝ) (r q : ℝ) : ℝ :=
  ∫ t in r..q,
    let f (x : Space) := u (x, t)
    let U := periodicLowFrequencyVelocity M f
    let Ψ := periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w (velocityFourierCoeff f)
    cellIntegral 0 (fun x => χ (t, x) * dotVelocity (Ψ x) (spatialAffineRemainder U (center t) (x - center t)))

set_option maxHeartbeats 1700000 in
/-- A charged Taylor test yields an interaction packet bundle supported
    on the fixed physical floor and a nonempty earlier input cluster.
    The cluster selects a first-hit record when its reset is below the
    frontier. The same registry applies at the first Taylor crossing
    detected from an excess in the original two-low charge. -/
theorem SolvesOn.exists_floorTaylor_input_crossing_registry
    {T ν r s minimumCharge M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r)
    (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (hM : 0 ≤ M) (N : ℕ) :
    ∃ B > (0 : ℝ), ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      let modes := annularCutoffModes M
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
        (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) →
        (∀ k l m z, ‖w k l m z‖ ≤ 1) →
        ∀ (center : ℝ → Space), ContinuousOn center (Icc r s) →
        ∀ (χ : ℝ × Space → ℝ), ContinuousOn χ (Icc r s ×ˢ univ) →
        (∃ C : Set Space, IsCompact C ∧ ∀ t ∈ Icc r s, ∀ x ∉ C, χ (t, x) = 0) →
        (∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, |χ (t, x)| ≤ 1) →
        (∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, χ (t, x) ≠ 0 → ‖x - center t‖ ≤ R) →
        let run := periodicFloorTaylorRunningWork M S N E hE₀ a ha ha₁ w u center χ r
        let bundle (q b : ℝ) := ∃ Q : Finset OwnershipInteractionPacketIndex,
          (∀ z ∈ Q, z.2 ∈ J ∧ (ownershipInputPacketModes z.2.1 ∩ modes).Nonempty ∧
            (ownershipInputPacketModes z.2.2 ∩ modes).Nonempty) ∧
          (b / (2 * B * Real.sqrt (q - r))) ^ 2 ≤
            (∑ z ∈ Q, ‖∫ t in Ioc r q, ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) ∧
          ∃ P ⊆ U, P.Nonempty ∧ (∀ z ∈ P, (ownershipInputPacketModes z ∩ modes).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records)
        (∀ {q b : ℝ}, q ∈ Ioc r s → minimumCharge ≤ b → b ≤ |run q| → bundle q b) ∧
        (1 ≤ M → ∀ {stop τ : ℝ}, stop ∈ Ioc r s → minimumCharge ≤ τ →
          let f (t : ℝ) (x : Space) := u (x, t)
          let c (t : ℝ) := velocityFourierCoeff (f t)
          let U (t : ℝ) := periodicLowFrequencyVelocity M (f t)
          let Ψ (t : ℝ) := periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w (c t)
          let A (t : ℝ) := fderiv ℝ (U t) (center t)
          let affine := ∫ t in r..stop, cellIntegral 0 (fun x => χ (t, x) * dotVelocity (Ψ t x) (A t (x - center t)))
          let outside := ∫ t in r..stop, cellIntegral 0 (fun x => (1 - χ (t, x)) * dotVelocity (Ψ t x) (U t x - U t (center t)))
          τ + |affine| + |outside| <
            |∫ t in r..stop, (⟪periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w (c t),
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
          ∃ q ∈ Ioo r stop, |run q| = τ ∧ (∀ t ∈ Ico r q, |run t| < τ) ∧ bundle q τ) := by
  obtain ⟨B, hB, htest⟩ := hu.exists_uniform_floorTaylorSourceTest_bound (R := R) hν hM N
  let modes := annularCutoffModes M
  obtain ⟨J, hpacket⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry hs hmin hB modes
  obtain ⟨frontier, hfrontier, records, hcard, hrecord, hfind⟩ :=
    hu.exists_registry_input_crossing_records_of_spatial_packets hr hrs hs hmin hB J
  refine ⟨B, hB, frontier, hfrontier, J, records, hcard, hrecord, ?_⟩
  intro K S E hE₀ hK hS a ha ha₁ haK w hw hw₁ center hc χ hχ hcomp hχ₁ hcore run bundle
  suffices hdetect : ∀ {q b : ℝ}, q ∈ Ioc r s → minimumCharge ≤ b → b ≤ |run q| → bundle q b by
    refine ⟨hdetect, ?_⟩
    intro hM₁ stop τ hstop hτ f c U Ψ A affine outside hexcess
    have hsub : Icc r stop ⊆ Icc r s := Icc_subset_Icc_right hstop.2
    have hc' : ContinuousOn center (Icc r stop) := hc.mono hsub
    have hχ' : ContinuousOn χ (Icc r stop ×ˢ univ) := hχ.mono (fun _ hz => ⟨hsub hz.1, hz.2⟩)
    obtain ⟨q, hq, hhit, hfirst⟩ := hu.exists_floorLowLow_taylor_first_crossing hν hr hstop.1.le
      (hstop.2.trans_lt hs) (hmin.trans_le hτ) M hM₁ S N E hE₀ a ha ha₁ w hw hw₁ center hc' χ hχ' hexcess
    have hhit' : |run q| = τ := hhit
    exact ⟨q, hq, hhit', hfirst, hdetect ⟨hq.1, hq.2.le.trans hstop.2⟩ hτ hhit'.symm.le⟩
  intro q b hq hb hcharge
  obtain ⟨C, hC, hsupp⟩ := hcomp
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let G (t : ℝ) := periodicFloorTaylorSourceTest M S N E hE₀ a ha ha₁ w (c t) (center t) (fun x => χ (t, x))
  let G' (t : ℝ) := G (max r t)
  have hcont : ContinuousOn G (Icc r s) :=
    continuousOn_periodicFloorTaylorSourceTest M S N E hE₀ a ha ha₁ w hw hw₁ c
      (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)) center hc χ hχ C hC hsupp
  have hcont' : ContinuousOn G' (Icc 0 s) :=
    hcont.comp (continuous_const.max continuous_id).continuousOn (fun t ht =>
      ⟨le_max_left _ _, max_le hrs.le ht.2⟩)
  have hnorm (t : ℝ) (ht : t ∈ Ioc r q) : ‖G' t‖ ≤ B := by
    rw [show G' t = G t from congrArg G (max_eq_right ht.1.le)]
    have ht' : t ∈ Icc r s := ⟨ht.1.le, ht.2.trans hq.2⟩
    have hcut : Continuous (fun x => χ (t, x)) :=
      continuousOn_univ.mp (hχ.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨ht', mem_univ x⟩))
    exact htest t ⟨hr.trans ht'.1, ht'.2.trans_lt hs⟩ K S E hE₀ hK hS a ha ha₁ haK
      w hw₁ (center t) (fun x => χ (t, x)) hcut (hχ₁ t ht') (hcore t ht')
  have hsupport (t : ℝ) (_ : t ∈ Ioc r q) (z : PeriodicSourceIndex) (hz : z ∉ sourceInputPairs modes) :
      physicalPeriodicSourceBasis.repr (G' t) z = 0 :=
    periodicFloorTaylorSourceTest_repr_eq_zero_of_notMem M S N E hE₀ a ha ha₁ w
      (c (max r t)) (center (max r t)) (fun x => χ (max r t, x)) z hz
  have hcharge' : b ≤ |∫ t in r..q, (⟪G' t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| := by
    refine hcharge.trans_eq (congrArg abs (intervalIntegral.integral_congr fun t ht => ?_))
    rw [uIcc_of_le hq.1.le] at ht
    have ht' : t ∈ Icc r s := ⟨ht.1, ht.2.trans hq.2⟩
    have hcut : Continuous (fun x => χ (t, x)) :=
      continuousOn_univ.mp (hχ.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨ht', mem_univ x⟩))
    rw [show G' t = G t from congrArg G (max_eq_right ht'.1)]
    exact (hu.floorTaylorSourceTest_pairing_eq_taylor ⟨hr.trans ht'.1, ht'.2.trans_lt hs⟩
      M S N E hE₀ a ha ha₁ w (center t) (fun x => χ (t, x)) hcut).symm
  obtain ⟨Q, hQ, hmass⟩ := hpacket modes (fun _ h => h) G' hcont' hr hq hb hnorm hsupport hcharge'
  obtain ⟨P, hP, hband, hhit⟩ := hfind modes hq hb Q hQ hmass
  refine ⟨Q, hQ, hmass, P, hP, ?_, hband, hhit⟩
  by_contra! hne
  rw [hne] at hhit
  rcases hhit with hreset | ⟨t, _, ht⟩
  · have h := hfrontier.trans_le hreset
    simp [SolvesOn.ownershipInputClusterPower] at h
  · have h := hfrontier.trans_eq (hrecord (∅, t) ht).2.2.1.symm
    simp [SolvesOn.ownershipInputClusterPower] at h

set_option maxHeartbeats 1950000 in
/-- At a Taylor crossing after subtracting the signed work of pairs whose
    two inputs are marked, the emitted input cluster lies outside the
    marked list. The same finite records apply under later marks. -/
theorem SolvesOn.exists_floorTaylor_unmarked_input_crossing_registry
    {T ν r s minimumCharge M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r)
    (hrs : r < s) (hs : s < T) (hmin : 0 < minimumCharge) (hM : 0 ≤ M) (N : ℕ) :
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      let modes := annularCutoffModes M
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∀ (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
        (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∈ S, k ≤ N) →
        ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
        (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
        ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m, Measurable (w k l m)) →
        (∀ k l m z, ‖w k l m z‖ ≤ 1) →
        ∀ (center : ℝ → Space), ContinuousOn center (Icc r s) →
        ∀ (χ : ℝ × Space → ℝ), ContinuousOn χ (Icc r s ×ˢ univ) →
        (∃ C : Set Space, IsCompact C ∧ ∀ t ∈ Icc r s, ∀ x ∉ C, χ (t, x) = 0) →
        (∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, |χ (t, x)| ≤ 1) →
        (∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, χ (t, x) ≠ 0 → ‖x - center t‖ ≤ R) →
        ∀ (marked : Finset OwnershipInputPacketIndex) {stop τ : ℝ}, stop ∈ Ioc r s → minimumCharge ≤ τ →
        let f (t : ℝ) (x : Space) := u (x, t)
        let c (t : ℝ) := velocityFourierCoeff (f t)
        let F := normalizedFourierSourceAt hu zero_lt_one 0
        let G (t : ℝ) := periodicFloorTaylorSourceTest M S N E hE₀ a ha ha₁ w (c t) (center t) (fun x => χ (t, x))
        let spent (q : ℝ) := ownershipMarkedPacketWork r q (ownershipMarkedInputPairs J marked) G F
        let run (q : ℝ) := periodicFloorTaylorRunningWork M S N E hE₀ a ha ha₁ w u center χ r q - spent q
        τ < |run stop| →
        ∃ q ∈ Ioo r stop, |run q| = τ ∧ (∀ t ∈ Ico r q, |run t| < τ) ∧
          ∃ P ⊆ labels, P.Nonempty ∧ (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ modes).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  obtain ⟨B, hB, htest⟩ := hu.exists_uniform_floorTaylorSourceTest_bound (R := R) hν hM N
  let modes := annularCutoffModes M
  obtain ⟨J, hpacket⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry_of_unmarked_charge hs hmin hB modes
  obtain ⟨frontier, hfrontier, records, hcard, hrec, hfind⟩ :=
    hu.exists_unmarked_registry_input_crossing_records hr hrs hs hmin hB J
  refine ⟨frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro K S E hE₀ hK hS a ha ha₁ haK w hw hw₁ center hc χ hχ hcomp hχ₁ hcore marked stop τ hstop hτ
    f c F G spent run hterminal
  obtain ⟨C, hC, hsupp⟩ := hcomp
  let pairs := ownershipMarkedInputPairs J marked
  have hsub : Icc r stop ⊆ Icc r s := Icc_subset_Icc_right hstop.2
  have hF : ContinuousOn F (Icc r s) := (hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr)
  have hG : ContinuousOn G (Icc r s) :=
    continuousOn_periodicFloorTaylorSourceTest M S N E hE₀ a ha ha₁ w hw hw₁ c
      (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)) center hc χ hχ C hC hsupp
  have hcut (t : ℝ) (ht : t ∈ Icc r s) : Continuous (fun x => χ (t, x)) :=
    continuousOn_univ.mp (hχ.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨ht, mem_univ x⟩))
  let work := periodicFloorTaylorRunningWork M S N E hE₀ a ha ha₁ w u center χ r
  have hwork_eq (q : ℝ) (hq : q ∈ Icc r s) : work q = ∫ t in r..q, (⟪G t, F t⟫_ℂ).re := by
    unfold work periodicFloorTaylorRunningWork
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hq.1] at ht
    have ht' : t ∈ Icc r s := ⟨ht.1, ht.2.trans hq.2⟩
    exact (hu.floorTaylorSourceTest_pairing_eq_taylor ⟨hr.trans ht'.1, ht'.2.trans_lt hs⟩
      M S N E hE₀ a ha ha₁ w (center t) (fun x => χ (t, x)) (hcut t ht')).symm
  have hwork : ContinuousOn work (Icc r stop) := by
    have hpair_cont := Complex.continuous_re.comp_continuousOn ((hG.mono hsub).inner (hF.mono hsub))
    have hint := hpair_cont.intervalIntegrable_of_Icc (μ := volume) hstop.1.le
    have hpair := intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc : r ∈ uIcc r stop)
    rw [uIcc_of_le hstop.1.le] at hpair
    exact hpair.congr (fun q hq => hwork_eq q (hsub hq))
  have hspent : ContinuousOn spent (Icc r stop) := by
    have hcoeff (z : OwnershipSpatialSourceIndex) :
        ContinuousOn (fun t => ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ)
          (Icc r stop) := by
      let L := innerSL ℂ (physicalSourcePacketAtom z)
      simpa only [physicalSourcePacketAnalysis_apply] using
        ((L.continuous.comp_continuousOn (hG.mono hsub)).inner (L.continuous.comp_continuousOn (hF.mono hsub)))
    have hsumCont := Complex.continuous_re.comp_continuousOn
      (continuousOn_finset_sum pairs fun z _ => hcoeff z)
    have hint := hsumCont.intervalIntegrable_of_Icc (μ := volume) hstop.1.le
    simpa only [spent, ownershipMarkedPacketWork, uIcc_of_le hstop.1.le] using
      intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc : r ∈ uIcc r stop)
  have hrun : ContinuousOn run (Icc r stop) := hwork.sub hspent
  have hreset : |run r| < τ := by
    simpa only [run, spent, periodicFloorTaylorRunningWork, ownershipMarkedPacketWork, intervalIntegral.integral_same, sub_zero,
      abs_zero] using hmin.trans_le hτ
  obtain ⟨q, hq, hhit, hfirst⟩ := exists_first_crossing hstop.1.le hrun.abs hreset hterminal.le
  have hqstop : q < stop := lt_of_le_of_ne hq.2 fun h => hterminal.ne (h ▸ hhit.symm)
  have hqs : q ∈ Ioc r s := ⟨hq.1, hq.2.trans hstop.2⟩
  let G' (t : ℝ) := G (max r t)
  have hG' : ContinuousOn G' (Icc 0 s) :=
    hG.comp (continuous_const.max continuous_id).continuousOn (fun t ht => ⟨le_max_left _ _, max_le hrs.le ht.2⟩)
  have hnorm (t : ℝ) (ht : t ∈ Ioc r q) : ‖G' t‖ ≤ B := by
    rw [show G' t = G t from congrArg G (max_eq_right ht.1.le)]
    have ht' : t ∈ Icc r s := ⟨ht.1.le, ht.2.trans hqs.2⟩
    exact htest t ⟨hr.trans ht'.1, ht'.2.trans_lt hs⟩ K S E hE₀ hK hS a ha ha₁ haK
      w hw₁ (center t) (fun x => χ (t, x)) (hcut t ht') (hχ₁ t ht') (hcore t ht')
  have hsupport (t : ℝ) (_ : t ∈ Ioc r q) (z : PeriodicSourceIndex) (hz : z ∉ sourceInputPairs modes) :
      physicalPeriodicSourceBasis.repr (G' t) z = 0 :=
    periodicFloorTaylorSourceTest_repr_eq_zero_of_notMem M S N E hE₀ a ha ha₁ w
      (c (max r t)) (center (max r t)) (fun x => χ (max r t, x)) z hz
  have hrunEq : run q = (∫ t in r..q, (⟪G' t, F t⟫_ℂ).re) - ownershipMarkedPacketWork r q pairs G' F := by
    apply congrArg₂ Sub.sub
    · change work q = _
      rw [hwork_eq q ⟨hq.1.le, hqs.2⟩]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hq.1.le] at ht
      exact congrArg (fun g : PhysicalPeriodicSource => (⟪g, F t⟫_ℂ).re) (congrArg G (max_eq_right ht.1)).symm
    · unfold ownershipMarkedPacketWork
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hq.1.le] at ht
      exact congrArg (fun g : PhysicalPeriodicSource =>
        (∑ z ∈ pairs, ⟪physicalSourcePacketAnalysis g z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re)
        (congrArg G (max_eq_right ht.1)).symm
  have hcharge : τ ≤ |(∫ t in r..q, (⟪G' t, F t⟫_ℂ).re) - ownershipMarkedPacketWork r q pairs G' F| := by
    rw [← hrunEq, hhit]
  obtain ⟨Q, hQ, hmass⟩ := hpacket modes (fun _ h => h) pairs G' hG' hr hqs hτ hnorm hsupport hcharge
  exact ⟨q, ⟨hq.1, hqstop⟩, hhit, hfirst, hfind modes marked hqs hτ Q hQ hmass⟩

end NavierStokes
