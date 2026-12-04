import PeriodicHighInputRegistry
import PeriodicFloorTaylorRegistry
import PeriodicFloorBlockEnergy
import PeriodicNearFloorRegistry
import PeriodicFloorDescendants
import PeriodicIntermediateAnnularFrontier

/-!
# The floor terms of the retained transition work

The selector, mask, and Fourier section come from the same total-work
crossing. Splitting the two input frequencies preserves that signed test.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

local notation "PacketTriple" => (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector)

/-- The part of the signed integral with both input frequencies above the floor. -/
noncomputable def PeriodicRetainedTransitionTest.highInputWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M r q : ℝ) : ℝ :=
  ∫ t in r..q,
    let c := velocityFourierCoeff (fun x => u (x, t))
    (⟪periodicHighMixedRegistrySourceTest M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.second test.selector c,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re

/-- The first crossing of the part of the signed test with both inputs
    above the floor, together with its source bundle and earlier inputs. -/
def PeriodicRetainedTransitionTest.AboveFloorCrossing
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M r q charge bound frontier gap : ℝ)
    (packets : Finset OwnershipSpatialSourceIndex) (records : Finset (Finset OwnershipInputPacketIndex × ℝ))
    (marked : Finset OwnershipInputPacketIndex := ∅) : Prop :=
  let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
  ∃ t ∈ Ioo r q, |test.highInputWork hu M r t| = charge ∧
    (∀ v ∈ Ico r t, |test.highInputWork hu M r v| < charge) ∧
    ∃ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2 ∈ packets ∧ (ownershipInputPacketModes z.2.1 ∩ D).Nonempty ∧
        (ownershipInputPacketModes z.2.2 ∩ D).Nonempty) ∧
      (charge / (2 * bound * Real.sqrt (t - r))) ^ 2 ≤
        (∑ z ∈ Q, ‖∫ v in Ioc r t, ⟪ownershipInteractionPacketAtom (r := r) (s := t) z v,
          normalizedFourierSourceAt hu zero_lt_one 0 v⟫_ℂ‖ ^ 2) ∧
      ∃ P ⊆ ownershipRegistryInputLabels packets, P.Nonempty ∧
        (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ D).Nonempty) ∧
        (∃ v ∈ Ioc r (t - gap), 2 * frontier ≤ hu.ownershipInputClusterPower P v) ∧
        (r ≤ t - gap ∧ frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ v ∈ Ioc r (t - gap), (P, v) ∈ records)

/-- The mask retains the above-floor profiles of the input packets
    already marked by the saturation queue. -/
def PeriodicRetainedTransitionTest.RetainsAboveFloorInputs
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (M deficit : ℝ) (marked : Finset OwnershipInputPacketIndex) : Prop :=
  let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
  ∀ j ∈ marked,
    let f := periodicSolenoidalSectionSignal E test.zeroNotMem (ownershipInverseGradientPacket D j)
    16 * (∑ i : Fin 3, ∫ z, (1 - test.mask z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
      ∂periodicMultiscaleMeasure) ≤ deficit ^ 2

/-- The spatial packets and first-hit records for above-floor work are
    chosen before the mask and signed selector. -/
structure RetainedAboveFloorRegistry {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (r s M charge : ℝ) (N : ℕ) where
  bound : ℝ
  bound_pos : 0 < bound
  input_gap : ℝ
  input_gap_pos : 0 < input_gap
  frontier : ℝ
  frontier_pos : 0 < frontier
  frontier_eq : frontier = recurrentInputRegistryFrontier u r s charge bound / 2
  deficit : ℝ
  deficit_pos : 0 < deficit
  packets : Finset OwnershipSpatialSourceIndex
  records : Finset (Finset OwnershipInputPacketIndex × ℝ)
  records_card : records.card ≤ 2 ^ (ownershipRegistryInputLabels packets).card
  records_first : ∀ e ∈ records, e.1 ⊆ ownershipRegistryInputLabels packets ∧ e.2 ∈ Ioc r s ∧
    hu.ownershipInputClusterPower e.1 e.2 = frontier ∧ ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < frontier
  record_of : ∀ P ⊆ ownershipRegistryInputLabels packets, ∀ t ∈ Ioc r s,
    hu.ownershipInputClusterPower P r < frontier → frontier ≤ hu.ownershipInputClusterPower P t →
    ∃ v ∈ Ioc r t, (P, v) ∈ records
  first_unmarked_crossing : ∀ {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (marked : Finset OwnershipInputPacketIndex),
    test.RetainsAboveFloorInputs M deficit marked →
    ∀ {q : ℝ}, q ∈ Ioc r s → charge < |test.highInputWork hu M r q| →
    test.AboveFloorCrossing hu M r q charge bound frontier input_gap packets records marked

theorem RetainedAboveFloorRegistry.first_crossing
    {T ν r s M charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedAboveFloorRegistry hu r s M charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {q : ℝ} (hq : q ∈ Ioc r s) (hbad : charge < |test.highInputWork hu M r q|) :
    test.AboveFloorCrossing hu M r q charge registry.bound registry.frontier registry.input_gap
      registry.packets registry.records :=
  registry.first_unmarked_crossing test ∅ (fun j hj => (Finset.notMem_empty j hj).elim) hq hbad

set_option maxHeartbeats 3700000 in
theorem SolvesOn.exists_retainedTransition_aboveFloor_registry
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) :
    ∃ testConstant > (0 : ℝ), ∀ {r s M charge : ℝ}, 0 ≤ r → r < s → s < T → 0 < charge → ∀ N : ℕ,
      ∃ registry : RetainedAboveFloorRegistry hu r s M charge N,
        registry.bound = testConstant * periodicDyadicScale (N : ℤ) ^ 5 := by
  classical
  obtain ⟨testConstant, htestConstant, htest⟩ := hu.exists_uniform_highMixedRegistrySourceTest_bound_pow hν
  refine ⟨testConstant, htestConstant, ?_⟩
  intro r s M charge hr hrs hs hcharge N
  let B := testConstant * periodicDyadicScale (N : ℤ) ^ 5
  have hB : 0 < B := mul_pos htestConstant (pow_pos (periodicDyadicScale_pos _) 5)
  let U := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  obtain ⟨J, θ, hθ, hJ⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry_excluding hs hcharge hB U
  let labels := ownershipRegistryInputLabels J
  obtain ⟨P₀, hP₀, hPcut⟩ := exists_uniform_norm_inverseGradientPacket_cuts U (zero_notMem_annularCutoffModes _) labels
  obtain ⟨A, hA, hpairBound⟩ := exists_norm_inner_finiteMixedSourceTest_le_of_retention N
  obtain ⟨C, hC, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let V := C * Real.sqrt (cellEnergy 0 u₀)
  let deficit := θ / (A * P₀ * V + 1)
  have hV : 0 ≤ V := mul_nonneg hC (Real.sqrt_nonneg _)
  have hsmall : A * P₀ * V * deficit ≤ θ := by
    have hden : 0 < A * P₀ * V + 1 := by positivity
    dsimp only [deficit]
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith only [hθ.le]
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr))
  let cap := max 1 C₀
  have hcap : 0 < cap := zero_lt_one.trans_le (le_max_left _ _)
  have hgrad (t : ℝ) (ht : t ∈ Icc r s) : cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ cap := by
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have hreg : physicalTime 1 0 t ∈ Ico 0 T := by
      rw [hclock]
      exact ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
    have hnorm := hC₀ t ht
    rw [normalizedFourierSourceAt, dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, hclock] at hnorm
    exact hnorm.trans (le_max_right _ _)
  let d := charge / (2 * B * Real.sqrt (s - r))
  let gap := d ^ 2 / (4 * cap ^ 2)
  let gradientPower (t : ℝ) := cellIntegral 0 (gradientSquared (fun x => u (x, t)))
  let budget := charge + ∫ t in Ioc r s, gradientPower t
  let frontier := recurrentInputRegistryFrontier u r s charge B / 2
  have hG₀ (t : ℝ) : 0 ≤ gradientPower t := integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGInt : IntegrableOn gradientPower (Ioc r s) :=
    (hu.integrableOn_slice_gradientSquared hs 0).mono_set fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩
  have hbudget : 0 < budget := add_pos_of_pos_of_nonneg hcharge (integral_nonneg hG₀)
  have hslen : 0 < s - r := sub_pos.mpr hrs
  have hd : 0 < d := by dsimp only [d]; positivity
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  have hfrontier : 0 < frontier := by
    change 0 < d ^ 2 / (2 * budget) / 2
    positivity
  obtain ⟨records, hcard, hrec, hfind⟩ := hu.exists_finite_input_cluster_crossing_registry (frontier := frontier) hr hs labels
  refine ⟨⟨B, hB, gap, hgap, frontier, hfrontier, rfl, deficit, by dsimp only [deficit]; positivity, J, records, hcard, hrec,
    hfind, ?_⟩, rfl⟩
  intro K E L test marked hretain q hq hbad
  let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let G (t : ℝ) := periodicHighMixedRegistrySourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.second test.selector (c t)
  have hG : ContinuousOn G (Icc 0 s) :=
    continuousOn_periodicHighMixedRegistrySourceTest M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.second test.selector test.selectorMeasurable test.selectorBound c
      (hu.continuousOn_velocityFourierCoeff hs)
  have hpair := Complex.continuous_re.comp_continuousOn
    ((hG.inner (hu.continuousOn_physicalPeriodicSource hs)).mono (Icc_subset_Icc hr hq.2))
  have hrun : ContinuousOn (test.highInputWork hu M r) (Icc r q) := by
    simpa only [PeriodicRetainedTransitionTest.highInputWork, uIcc_of_le hq.1.le, G, c] using
      intervalIntegral.continuousOn_primitive_interval' (hpair.intervalIntegrable_of_Icc (μ := volume) hq.1.le)
        (left_mem_uIcc : r ∈ uIcc r q)
  have hreset : |test.highInputWork hu M r r| < charge := by
    simpa only [PeriodicRetainedTransitionTest.highInputWork, intervalIntegral.integral_same, abs_zero] using hcharge
  obtain ⟨t, ht, hhit, hfirst⟩ := exists_first_crossing hq.1.le hrun.abs hreset hbad.le
  have htq : t < q := ht.2.lt_of_ne (fun h => hbad.ne (h ▸ hhit.symm))
  have hts : t ∈ Ioc r s := ⟨ht.1, ht.2.trans hq.2⟩
  have hDU : D ⊆ U := (Finset.filter_subset _ _).trans (retainedRegistryInputModes_subset_cutoff N E test.zeroNotMem)
  have hDE : D ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  let residual (z : OwnershipSpatialSourceIndex) := if test.second then z.2 else z.1
  let opposite (z : OwnershipSpatialSourceIndex) := if test.second then z.1 else z.2
  let markedPairs := J.filter (fun z => residual z ∈ marked)
  have hlabel (z : OwnershipSpatialSourceIndex) (hz : z ∈ J) : residual z ∈ labels ∧ opposite z ∈ labels := by
    have h₁ : z.1 ∈ labels := Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz)
    have h₂ : z.2 ∈ labels := Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz)
    cases hs : test.second
    · simpa only [residual, opposite, hs, Bool.false_eq_true, if_false] using (And.intro h₁ h₂)
    · simpa only [residual, opposite, hs, if_true] using (And.intro h₂ h₁)
  have hmarked (v : ℝ) (hv : v ∈ Ioc r t) (z : OwnershipSpatialSourceIndex) (hz : z ∈ markedPairs) :
      ‖physicalSourcePacketAnalysis (G v) z‖ ≤ θ := by
    obtain ⟨hzJ, hzmark⟩ := Finset.mem_filter.mp hz
    let cut (n : WaveVector) := if n ∈ D then c v n else 0
    let g := ownershipInverseGradientPacket D (residual z)
    have hreg : v ∈ Ico 0 T := ⟨hr.trans hv.1.le, hv.2.trans_lt (hts.2.trans_lt hs)⟩
    have hVv : ∀ i, ‖periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound cut i‖ ≤ V :=
      hloc K E test.zeroNotMem test.sectionCovered test.mask test.maskMeasurable test.maskBound test.maskSupported
        cut _ (Real.sqrt_nonneg _) (hu.norm_cutSolenoidalSection_le_initial hν hreg D E test.zeroNotMem hDE)
    have hg (i : Fin 3) : ‖periodicSolenoidalSectionSignal E test.zeroNotMem g i -
        periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound g i‖ ≤ deficit :=
      le_of_sq_le_sq ((norm_sq_periodicLerayLocalizedSectionSignal_sub_le_frame_deficit E test.zeroNotMem
        test.mask test.maskMeasurable test.maskBound g i).trans (hretain (residual z) hzmark)) (by dsimp only [deficit]; positivity)
    rw [physicalSourcePacketAnalysis_apply, ← inner_conj_symm, Complex.norm_conj]
    exact (hpairBound K test.shells E test.zeroNotMem test.sectionCovered (fun k hk => (test.shellsBelow k hk).le)
      test.mask test.maskMeasurable test.maskBound test.maskSupported test.second test.selector test.selectorMeasurable
      test.selectorBound D (c v) z P₀ V deficit hP₀ hV (by dsimp only [deficit]; positivity)
      (hPcut E test.zeroNotMem D hDU hDE (opposite z) (hlabel z hzJ).2) hVv hg).trans hsmall
  obtain ⟨Q, hQ, hmass⟩ := hJ D hDU markedPairs (Finset.filter_subset _ _) G hG hr hts le_rfl
    (fun v hv => htest N v ⟨hr.trans hv.1.le, hv.2.trans_lt (hts.2.trans_lt hs)⟩ K test.shells E test.zeroNotMem
      test.sectionCovered test.shellsBelow test.mask test.maskMeasurable test.maskBound test.maskSupported
      test.second test.selector test.selectorBound M)
    (fun _ _ z hz => finitePeriodicSourceTest_one_repr_eq_zero_of_notMem _ _ z hz) hmarked hhit.ge
  let P := Q.image (fun z => residual z.2)
  let O := Q.image (fun z => opposite z.2)
  have hP : P ⊆ labels := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact (hlabel z.2 (hQ z hz).1).1
  have hcontact (j : OwnershipInputPacketIndex) (hj : j ∈ P) : j ∉ marked ∧ (ownershipInputPacketModes j ∩ D).Nonempty := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    refine ⟨fun hm => (hQ z hz).2.1 (Finset.mem_filter.mpr ⟨(hQ z hz).1, hm⟩), ?_⟩
    cases hsecond : test.second
    · simpa only [residual, hsecond, Bool.false_eq_true, if_false] using (hQ z hz).2.2.1
    · simpa only [residual, hsecond, if_true] using (hQ z hz).2.2.2
  have hd' : d ≤ charge / (2 * B * Real.sqrt (t - r)) :=
    div_le_div_of_nonneg_left hcharge.le (mul_pos (by positivity) (Real.sqrt_pos.mpr (sub_pos.mpr ht.1)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right hts.2 r)) (by positivity))
  have hmass' := (pow_le_pow_left₀ hd.le hd' 2).trans hmass
  have hopp : (∫ v in Ioc r t, hu.ownershipInputClusterPower O v) ≤ budget := calc
    _ ≤ ∫ v in Ioc r t, gradientPower v :=
      hu.integral_ownershipInputClusterPower_le_gradient hr (hts.2.trans_lt hs) O 0
    _ ≤ ∫ v in Ioc r s, gradientPower v :=
      setIntegral_mono_set hGInt (ae_of_all _ hG₀) (.of_forall (Ioc_subset_Ioc_right hts.2))
    _ ≤ budget := le_add_of_nonneg_left hcharge.le
  obtain ⟨v, hv, hpower⟩ := hu.exists_earlier_ownership_residual_input_power_with_gap hr hts hs hd hcap hbudget
    Q O P test.second (fun _ hz => Finset.mem_image_of_mem _ hz) (fun _ hz => Finset.mem_image_of_mem _ hz) hgrad hopp hmass'
  have hpower₂ : 2 * frontier ≤ hu.ownershipInputClusterPower P v := by
    rw [show 2 * frontier = d ^ 2 / (2 * budget) by
      change 2 * (d ^ 2 / (2 * budget) / 2) = _
      ring]
    exact hpower
  have hlevel : frontier ≤ hu.ownershipInputClusterPower P v :=
    (le_mul_of_one_le_left hfrontier.le (by norm_num)).trans hpower₂
  have hPne : P.Nonempty := by
    by_contra! hp
    rw [hp, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hlevel
    exact hfrontier.not_ge hlevel
  refine ⟨t, ⟨ht.1, htq⟩, hhit, hfirst, Q, (fun z hz => ⟨(hQ z hz).1, (hQ z hz).2.2⟩), hmass,
    P, hP, hPne, hcontact, ⟨v, hv, hpower₂⟩, ?_⟩
  by_cases hresetP : frontier ≤ hu.ownershipInputClusterPower P r
  · exact Or.inl ⟨hv.1.le.trans hv.2, hresetP⟩
  · obtain ⟨v', hv', hv'record⟩ := hfind P hP v ⟨hv.1, hv.2.trans ((sub_le_self _ hgap.le).trans hts.2)⟩
      (lt_of_not_ge hresetP) hlevel
    exact Or.inr ⟨v', ⟨hv'.1, hv'.2.trans hv.2⟩, hv'record⟩

/-- The localized transport term and the one-low terms involving a high
    residual. The placement with localized first input has just one term. -/
noncomputable def PeriodicRetainedTransitionTest.floorTransportResidual
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (M : ℝ) (c : WaveVector → ComplexVelocity) : ℂ :=
  let D := retainedRegistryInputModes N E
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
  let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
  let g := periodicSolenoidalSectionSignal E test.zeroNotMem lo
  let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d
  let h := periodicSolenoidalSectionSignal E test.zeroNotMem hi - v
  let run := fun f => periodicDyadicConvectionAnalysisSum test.shells f test.selector
  if test.second then run ![v, g, v] else run ![g, v, v] + run ![g, h, v] + run ![h, g, v]

/-- The low advecting velocity acting on the localized velocity in both
    high slots, evaluated with the retained selector. -/
noncomputable def PeriodicRetainedTransitionTest.floorLowFirstTransport
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (M : ℝ) (c : WaveVector → ComplexVelocity) : ℂ :=
  let D := retainedRegistryInputModes N E
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
  let g := periodicSolenoidalSectionSignal E test.zeroNotMem lo
  let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d
  periodicDyadicConvectionAnalysisSum test.shells ![g, v, v] test.selector

private theorem continuousOn_floorTransport_terms {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector}
    {L : ℝ} {I : Set ℝ} (test : PeriodicRetainedTransitionTest K N E L) (M : ℝ)
    (c : ℝ → WaveVector → ComplexVelocity) (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun t => test.floorTransportResidual M (c t)) I ∧
      ContinuousOn (fun t => test.floorLowFirstTransport M (c t)) I := by
  let D := retainedRegistryInputModes N E
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
  let lo (t : ℝ) (n : WaveVector) := if frequencyMagnitude n ≤ M then d t n else 0
  let hi (t : ℝ) (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d t n
  let g (t : ℝ) := periodicSolenoidalSectionSignal E test.zeroNotMem (lo t)
  let v (t : ℝ) := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound (d t)
  let h (t : ℝ) := periodicSolenoidalSectionSignal E test.zeroNotMem (hi t) - v t
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) I := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using hc n
    · simp only [d, if_neg hn]
      exact continuousOn_const
  have hlo (n : WaveVector) : ContinuousOn (fun t => lo t n) I := by
    by_cases hn : frequencyMagnitude n ≤ M
    · simpa only [lo, if_pos hn] using hd n
    · simp only [lo, if_neg hn]
      exact continuousOn_const
  have hhi (n : WaveVector) : ContinuousOn (fun t => hi t n) I := by
    by_cases hn : frequencyMagnitude n ≤ M
    · simp only [hi, if_pos hn]
      exact continuousOn_const
    · simpa only [hi, if_neg hn] using hd n
  have hg := continuousOn_periodicSolenoidalSectionSignal E test.zeroNotMem lo hlo
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d hd
  have hh (j : Fin 3) : ContinuousOn (fun t => h t j) I :=
    (continuousOn_periodicSolenoidalSectionSignal E test.zeroNotMem hi hhi j).sub (hv j)
  have hwork (x y z : ℝ → Fin 3 → PeriodicMeanZeroL2)
      (hx : ∀ j, ContinuousOn (fun t => x t j) I) (hy : ∀ j, ContinuousOn (fun t => y t j) I)
      (hz : ∀ j, ContinuousOn (fun t => z t j) I) :
      ContinuousOn (fun t => periodicDyadicConvectionAnalysisSum test.shells ![x t, y t, z t] test.selector) I := by
    apply continuousOn_periodicDyadicConvectionAnalysisSum
    · intro i j
      fin_cases i
      · exact hx j
      · exact hy j
      · exact hz j
    · exact test.selectorMeasurable
    · exact test.selectorBound
  refine ⟨?_, hwork g v v hg hv hv⟩
  by_cases hsecond : test.second = true
  · simpa only [PeriodicRetainedTransitionTest.floorTransportResidual, hsecond, if_true] using hwork v g v hv hg hv
  · simpa only [PeriodicRetainedTransitionTest.floorTransportResidual, hsecond, if_false] using
      ((hwork g v v hg hv hv).add (hwork g h v hg hh hv)).add (hwork h g v hh hg hv)

set_option maxHeartbeats 1800000 in
private theorem SolvesOn.retainedTransition_floor_source_pairing {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector}
    {L T ν t M : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (hM : ∀ k ∈ K, M ≤ periodicDyadicScale k) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let a := test.mask
    let ha := test.maskMeasurable
    let ha₁ := test.maskBound
    let F := normalizedFourierSourceAt hu zero_lt_one 0 t
    ⟪periodicFloorMixedRegistrySourceTest M test.shells N E test.zeroNotMem a ha ha₁ test.second test.selector c, F⟫_ℂ =
      test.floorTransportResidual M c + if test.second then 0 else
        ⟪periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem a ha ha₁ test.selector c, F⟫_ℂ := by
  classical
  intro c a ha ha₁ F
  let S := test.shells
  let w := test.selector
  let D := retainedRegistryInputModes N E
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
  let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
  let g := periodicSolenoidalSectionSignal E test.zeroNotMem lo
  let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem a ha ha₁ d
  let h := periodicSolenoidalSectionSignal E test.zeroNotMem hi - v
  by_cases hsecond : test.second = true
  · have hv : periodicLerayLocalizedSectionSignal E test.zeroNotMem a ha ha₁ hi = v :=
      (periodicLerayLocalizedSectionSignal_eq_remove_low_input K E test.zeroNotMem M hM
        a ha ha₁ test.maskSupported d).symm
    have hvlo : periodicLerayLocalizedSectionSignal E test.zeroNotMem a ha ha₁ lo = 0 :=
      periodicLerayLocalizedSectionSignal_eq_zero_of_below_floor K E test.zeroNotMem M hM
        a ha ha₁ test.maskSupported lo (fun _ hn => if_neg hn.not_ge)
    have hpair := hu.floorMixedRegistrySourceTest_pairing_low_second ht K M hM S N E test.zeroNotMem
      a ha ha₁ test.maskSupported w test.selectorMeasurable test.selectorBound
    change _ = periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E test.zeroNotMem a ha ha₁ hi lo v true) w at hpair
    rw [show periodicMixedInputSignals E test.zeroNotMem a ha ha₁ hi lo v true = ![v, g, v] by
      simp [periodicMixedInputSignals, hv, hvlo, g]] at hpair
    simpa only [PeriodicRetainedTransitionTest.floorTransportResidual, hsecond, if_true, add_zero] using hpair
  · have hs : test.second = false := by
      cases hb : test.second with
      | false => rfl
      | true => exact (hsecond hb).elim
    have hpair := hu.floorMixedRegistrySourceTest_pairing_split_highResidual ht K M hM S N E test.zeroNotMem
      a ha ha₁ test.maskSupported w test.selectorMeasurable test.selectorBound
    change _ = periodicDyadicConvectionAnalysisSum S ![g, v, v] w + periodicDyadicConvectionAnalysisSum S ![g, g, v] w +
      periodicDyadicConvectionAnalysisSum S ![g, h, v] w + periodicDyadicConvectionAnalysisSum S ![h, g, v] w at hpair
    let low := D.filter (fun n => frequencyMagnitude n ≤ M)
    have hlow₀ : (0 : WaveVector) ∉ low := fun hz => test.zeroNotMem
      (Finset.filter_subset _ _ (Finset.filter_subset _ _ hz))
    have hlo : lo = fun n => if n ∈ low then c n else 0 := by
      funext n
      by_cases hn : frequencyMagnitude n ≤ M <;> simp [lo, d, low, hn]
    have hll := hu.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest ht S low low hlow₀ hlow₀
      (periodicSolenoidalSectionLinear E test.zeroNotMem) (periodicSolenoidalSectionLinear E test.zeroNotMem)
      v w test.selectorMeasurable test.selectorBound
    change ⟪periodicFloorLowLowSourceTest M S N E test.zeroNotMem a ha ha₁ w c, F⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S ![periodicSolenoidalSectionSignal E test.zeroNotMem (fun n => if n ∈ low then c n else 0),
        periodicSolenoidalSectionSignal E test.zeroNotMem (fun n => if n ∈ low then c n else 0), v] w at hll
    rw [← hlo] at hll
    rw [hs]
    simp only [PeriodicRetainedTransitionTest.floorTransportResidual, hs, Bool.false_eq_true, if_false]
    rw [hpair, hll]
    abel

/-- Signed transport and high residual work in the floor part of the test. -/
noncomputable def PeriodicRetainedTransitionTest.floorTransportResidualWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (M : ℝ) (u : Velocity) (r q : ℝ) : ℝ :=
  ∫ t in r..q, (test.floorTransportResidual M (velocityFourierCoeff (fun x => u (x, t)))).re

private noncomputable def floorTransportInputModes (N : ℕ) (E : Finset WaveVector) (M : ℝ) (low : Bool) : Finset WaveVector :=
  (retainedRegistryInputModes N E).filter (fun n => if low then frequencyMagnitude n ≤ M else M < frequencyMagnitude n)

private noncomputable def floorTransportInputPairs (N : ℕ) (E : Finset WaveVector) (M : ℝ) (lowSecond : Bool) : Finset PeriodicSourceIndex :=
  ((floorTransportInputModes N E M (!lowSecond)).product (Finset.univ : Finset (Fin 3))).product
    ((floorTransportInputModes N E M lowSecond).product (Finset.univ : Finset (Fin 3)))

private theorem mem_floorTransportInputPairs {N : ℕ} {E : Finset WaveVector} {M : ℝ} {lowSecond : Bool} {z : PeriodicSourceIndex} :
    z ∈ floorTransportInputPairs N E M lowSecond ↔
      z.1.1 ∈ floorTransportInputModes N E M (!lowSecond) ∧ z.2.1 ∈ floorTransportInputModes N E M lowSecond := by
  simp [floorTransportInputPairs]

/-- The source for one placement of the low input in the retained
    transport and one-low residual. Each source has its own two input cuts. -/
private noncomputable def PeriodicRetainedTransitionTest.floorTransportSource
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (M : ℝ) (lowSecond : Bool) (c : WaveVector → ComplexVelocity) : PhysicalPeriodicSource :=
  let d (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then c n else 0
  let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d
  let F := periodicSolenoidalSectionLinear E test.zeroNotMem
  let R := F - periodicLocalizedSectionLinear E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
  let J := floorTransportInputPairs N E M lowSecond
  let raw := finitePeriodicSourceTest 1 J (periodicSectionSourceKernel test.shells F F v test.selector)
  let residual := finitePeriodicSourceTest 1 J (periodicSectionSourceKernel test.shells R F v test.selector)
  if lowSecond then
    if test.second then raw - residual else residual
  else if test.second then 0 else raw

set_option maxHeartbeats 1400000 in
private theorem SolvesOn.floorTransportSource_pairing_eq_residual
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν M t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (test : PeriodicRetainedTransitionTest K N E L) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    ⟪test.floorTransportSource M false c, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ +
      ⟪test.floorTransportSource M true c, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ = test.floorTransportResidual M c := by
  intro c
  let D := retainedRegistryInputModes N E
  let Dₗ := floorTransportInputModes N E M true
  let Dₕ := floorTransportInputModes N E M false
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
  let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
  let F := periodicSolenoidalSectionLinear E test.zeroNotMem
  let P := periodicLocalizedSectionLinear E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
  let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d
  let g := F lo
  let h := F hi - v
  let run (x y : Fin 3 → PeriodicMeanZeroL2) := periodicDyadicConvectionAnalysisSum test.shells ![x, y, v] test.selector
  let testSource (lowSecond : Bool) (A : (WaveVector → ComplexVelocity) →ₗ[ℂ] (Fin 3 → PeriodicMeanZeroL2)) :=
    finitePeriodicSourceTest 1 (floorTransportInputPairs N E M lowSecond) (periodicSectionSourceKernel test.shells A F v test.selector)
  let pairing (lowSecond : Bool) (A : (WaveVector → ComplexVelocity) →ₗ[ℂ] (Fin 3 → PeriodicMeanZeroL2)) :=
    ⟪testSource lowSecond A, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ
  have hlo : (fun n => if n ∈ Dₗ then c n else 0) = lo := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M <;> simp [Dₗ, floorTransportInputModes, lo, d, D, hn]
  have hhi : (fun n => if n ∈ Dₕ then c n else 0) = hi := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M
    · simp [Dₕ, floorTransportInputModes, hi, hn, not_lt_of_ge hn]
    · simp [Dₕ, floorTransportInputModes, hi, d, D, hn, lt_of_not_ge hn]
  have hzero (low : Bool) : (0 : WaveVector) ∉ floorTransportInputModes N E M low := fun hn =>
    test.zeroNotMem (Finset.filter_subset _ _ (Finset.filter_subset _ _ hn))
  have h₁ : pairing false F = run g (F hi) := by
    have h := hu.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest ht test.shells Dₗ Dₕ (hzero true) (hzero false)
      F F v test.selector test.selectorMeasurable test.selectorBound
    change pairing false F = run (F fun n => if n ∈ Dₗ then c n else 0) (F fun n => if n ∈ Dₕ then c n else 0) at h
    rw [hlo, hhi] at h
    exact h
  have h₂ : pairing true F = run (F hi) g := by
    have h := hu.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest ht test.shells Dₕ Dₗ (hzero false) (hzero true)
      F F v test.selector test.selectorMeasurable test.selectorBound
    change pairing true F = run (F fun n => if n ∈ Dₕ then c n else 0) (F fun n => if n ∈ Dₗ then c n else 0) at h
    rw [hhi, hlo] at h
    exact h
  have hv : P hi = v := by
    simpa only [P, v, periodicLocalizedSectionLinear_apply, hi] using
      (periodicLerayLocalizedSectionSignal_eq_remove_low_input K E test.zeroNotMem M hKM
        test.mask test.maskMeasurable test.maskBound test.maskSupported d).symm
  have h₃ : pairing true (F - P) = run h g := by
    have hpair := hu.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest ht test.shells Dₕ Dₗ (hzero false) (hzero true)
      (F - P) F v test.selector test.selectorMeasurable test.selectorBound
    change pairing true (F - P) = run ((F - P) fun n => if n ∈ Dₕ then c n else 0) (F fun n => if n ∈ Dₗ then c n else 0) at hpair
    rw [hhi, hlo, LinearMap.sub_apply, hv] at hpair
    exact hpair
  have hsum : v + h = F hi := by simp [h]
  have hfirst : run g (F hi) = run g v + run g h :=
    (congrArg (run g) hsum).symm.trans
      (periodicDyadicConvectionAnalysisSum_add_second test.shells g v h v test.selector test.selectorMeasurable test.selectorBound)
  have hsecond : run (F hi) g = run v g + run h g :=
    (congrArg (fun x => run x g) hsum).symm.trans
      (periodicDyadicConvectionAnalysisSum_add_first test.shells v h g v test.selector test.selectorMeasurable test.selectorBound)
  cases hb : test.second
  · simp only [PeriodicRetainedTransitionTest.floorTransportSource, PeriodicRetainedTransitionTest.floorTransportResidual,
      hb, Bool.false_eq_true, if_false, if_true]
    change pairing false F + pairing true (F - P) = run g v + run g h + run h g
    rw [h₁, h₃, hfirst]
  · simp only [PeriodicRetainedTransitionTest.floorTransportSource, PeriodicRetainedTransitionTest.floorTransportResidual,
      hb, Bool.false_eq_true, if_false, if_true, inner_zero_left, inner_sub_left, zero_add]
    change pairing true F - pairing true (F - P) = run v g
    rw [h₂, h₃, hsecond, add_sub_cancel_right]

private theorem continuousOn_floorTransportSource
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M : ℝ} {I : Set ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (lowSecond : Bool) (c : ℝ → WaveVector → ComplexVelocity) (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun t => test.floorTransportSource M lowSecond (c t)) I := by
  let d (t : ℝ) (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then c t n else 0
  let v (t : ℝ) := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound (d t)
  let F := periodicSolenoidalSectionLinear E test.zeroNotMem
  let R := F - periodicLocalizedSectionLinear E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
  let J := floorTransportInputPairs N E M lowSecond
  let S (A : (WaveVector → ComplexVelocity) →ₗ[ℂ] (Fin 3 → PeriodicMeanZeroL2)) (t : ℝ) :=
    finitePeriodicSourceTest 1 J (periodicSectionSourceKernel test.shells A F (v t) test.selector)
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) I := by
    by_cases hn : n ∈ retainedRegistryInputModes N E
    · simpa only [d, if_pos hn] using hc n
    · simp only [d, if_neg hn]
      exact continuousOn_const
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d hd
  have hS (A) : ContinuousOn (S A) I := continuousOn_finitePeriodicSourceTest_one J _ fun z _ =>
    continuousOn_periodicSectionSourceKernel test.shells A F v hv test.selector test.selectorMeasurable test.selectorBound z
  change ContinuousOn (fun t => if lowSecond then if test.second then S F t - S R t else S R t else if test.second then 0 else S F t) I
  cases lowSecond <;> cases test.second <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact hS F
  · exact continuousOn_const
  · exact hS R
  · exact (hS F).sub (hS R)

private theorem floorTransportSource_repr_eq_zero
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (lowSecond : Bool) (c : WaveVector → ComplexVelocity) (z : PeriodicSourceIndex) (hz : z ∉ floorTransportInputPairs N E M lowSecond) :
    physicalPeriodicSourceBasis.repr (test.floorTransportSource M lowSecond c) z = 0 := by
  cases lowSecond <;> cases hb : test.second <;>
    simp only [PeriodicRetainedTransitionTest.floorTransportSource, hb, Bool.false_eq_true, if_false, if_true, map_zero, lp.coeFn_zero,
      Pi.zero_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, finitePeriodicSourceTest_one_repr_eq_zero_of_notMem _ _ _ hz, sub_zero]

private theorem SolvesOn.exists_uniform_floorTransportSource_bound_pow {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) {K : Finset ℤ} {E : Finset WaveVector} {L M t : ℝ}
      (test : PeriodicRetainedTransitionTest K N E L), t ∈ Ico 0 T → ∀ lowSecond,
      ‖test.floorTransportSource M lowSecond (velocityFourierCoeff (fun x => u (x, t)))‖ ≤
        C * periodicDyadicScale (N : ℤ) ^ 5 := by
  obtain ⟨C, hC, htest⟩ := hu.exists_uniform_retainedSectionSourceTest_bound_pow hν
  refine ⟨2 * C, by positivity, ?_⟩
  intro N K E L M t test ht lowSecond
  let B := C * periodicDyadicScale (N : ℤ) ^ 5
  have hB : 0 < B := mul_pos hC (pow_pos (periodicDyadicScale_pos _) 5)
  let D := retainedRegistryInputModes N E
  let J := floorTransportInputPairs N E M lowSecond
  let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
  let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d
  let F := periodicSolenoidalSectionLinear E test.zeroNotMem
  let R := F - periodicLocalizedSectionLinear E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
  let raw := finitePeriodicSourceTest 1 J (periodicSectionSourceKernel test.shells F F v test.selector)
  let residual := finitePeriodicSourceTest 1 J (periodicSectionSourceKernel test.shells R F v test.selector)
  have hJ : J ⊆ sourceInputPairs D := by
    intro z hz
    obtain ⟨h₀, h₁⟩ := mem_floorTransportInputPairs.mp hz
    exact mem_sourceInputPairs.mpr ⟨(Finset.mem_filter.mp h₀).1, (Finset.mem_filter.mp h₁).1⟩
  have hRaw : ‖raw‖ ≤ B := htest N t ht K test.shells E test.zeroNotMem test.sectionCovered
    (fun k hk => (test.shellsBelow k hk).le) test.mask test.maskMeasurable test.maskBound test.maskSupported test.selector
    test.selectorBound J hJ false false
  have hRes : ‖residual‖ ≤ B := htest N t ht K test.shells E test.zeroNotMem test.sectionCovered
    (fun k hk => (test.shellsBelow k hk).le) test.mask test.maskMeasurable test.maskBound test.maskSupported test.selector
    test.selectorBound J hJ true false
  rw [mul_assoc]
  change ‖if lowSecond then if test.second then raw - residual else residual else if test.second then 0 else raw‖ ≤ 2 * B
  cases lowSecond <;> cases test.second <;> simp only [Bool.false_eq_true, if_false, if_true]
  · linarith only [hRaw, hB]
  · rw [norm_zero]
    positivity
  · linarith only [hRes, hB]
  · exact (norm_sub_le _ _).trans (by linarith only [hRaw, hRes])

/-- A common coefficient for the transport test bound at every cutoff. -/
noncomputable def SolvesOn.floorTransportTestConstant {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) : ℝ :=
  if hν : 0 ≤ ν then Classical.choose (hu.exists_uniform_floorTransportSource_bound_pow hν) else 1

theorem SolvesOn.floorTransportTestConstant_pos {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) :
    0 < hu.floorTransportTestConstant := by
  rw [floorTransportTestConstant, dif_pos hν]
  exact (Classical.choose_spec (hu.exists_uniform_floorTransportSource_bound_pow hν)).1

/-- Mark the pairs whose high input in this placement is represented
    in the active hull. The opposite input keeps its original cut. -/
private noncomputable def floorTransportMarkedPairs (packets : Finset OwnershipSpatialSourceIndex)
    (markedHigh : Finset OwnershipInputPacketIndex) (lowSecond : Bool) : Finset OwnershipSpatialSourceIndex := by
  classical
  exact packets.filter (fun z => (if lowSecond then z.1 else z.2) ∈ markedHigh)

/-- The marked high-input work for one placement of the low input. -/
noncomputable def PeriodicRetainedTransitionTest.floorTransportMarkedWorkInPlacement
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (M r q : ℝ) (packets : Finset OwnershipSpatialSourceIndex) (markedHigh : Finset OwnershipInputPacketIndex)
    (lowSecond : Bool) : ℝ :=
  let G (second : Bool) (t : ℝ) := test.floorTransportSource M second (velocityFourierCoeff (fun x => u (x, t)))
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  ownershipMarkedPacketWork r q (floorTransportMarkedPairs packets markedHigh lowSecond) (G lowSecond) F

/-- The exact part of the signed transport work carried by marked high
    input packets, with the low input in either placement. -/
noncomputable def PeriodicRetainedTransitionTest.floorTransportMarkedWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (M r q : ℝ) (packets : Finset OwnershipSpatialSourceIndex) (markedHigh : Finset OwnershipInputPacketIndex) : ℝ :=
  test.floorTransportMarkedWorkInPlacement hu M r q packets markedHigh false +
    test.floorTransportMarkedWorkInPlacement hu M r q packets markedHigh true

/-- Transport work available to create a new high-input record. -/
noncomputable def PeriodicRetainedTransitionTest.floorTransportUnmarkedWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (M r q : ℝ) (packets : Finset OwnershipSpatialSourceIndex) (markedHigh : Finset OwnershipInputPacketIndex) : ℝ :=
  test.floorTransportResidualWork M u r q - test.floorTransportMarkedWork hu M r q packets markedHigh

@[simp] theorem PeriodicRetainedTransitionTest.floorTransportUnmarkedWork_empty
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (M r q : ℝ) (packets : Finset OwnershipSpatialSourceIndex) :
    test.floorTransportUnmarkedWork hu M r q packets ∅ = test.floorTransportResidualWork M u r q := by
  classical
  simp [floorTransportUnmarkedWork, floorTransportMarkedWork, floorTransportMarkedWorkInPlacement,
    floorTransportMarkedPairs, ownershipMarkedPacketWork]

@[simp] theorem PeriodicRetainedTransitionTest.floorTransportUnmarkedWork_reset
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (M r : ℝ) (packets : Finset OwnershipSpatialSourceIndex) (markedHigh : Finset OwnershipInputPacketIndex) :
    test.floorTransportUnmarkedWork hu M r r packets markedHigh = 0 := by
  simp [floorTransportUnmarkedWork, floorTransportResidualWork, floorTransportMarkedWork,
    floorTransportMarkedWorkInPlacement, ownershipMarkedPacketWork]

/-- A subinterval uses the same receiver and marks as the two queue prefixes. -/
theorem PeriodicRetainedTransitionTest.floorTransportUnmarkedWork_eq_prefix_sub
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν M r a q : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex)
    (hr : 0 ≤ r) (hra : r ≤ a) (haq : a ≤ q) (hq : q < T) :
    let work (v w : ℝ) := test.floorTransportUnmarkedWork hu M v w J marked
    work a q = work r q - work r a := by
  intro work
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let raw (t : ℝ) := (test.floorTransportResidual M (c t)).re
  let G (lowSecond : Bool) (t : ℝ) := test.floorTransportSource M lowSecond (c t)
  let markedWork (lowSecond : Bool) (v w : ℝ) :=
    ownershipMarkedPacketWork v w (floorTransportMarkedPairs J marked lowSecond) (G lowSecond) F
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
  have hF : ContinuousOn F (Icc r q) :=
    (hu.continuousOn_physicalPeriodicSource hq).mono (Icc_subset_Icc_left hr)
  have hraw : ContinuousOn raw (Icc r q) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_floorTransport_terms test M c hc).1
  have hadd : (∫ t in r..a, raw t) + (∫ t in a..q, raw t) = ∫ t in r..q, raw t :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hraw.mono (Icc_subset_Icc_right haq)).intervalIntegrable_of_Icc hra)
      ((hraw.mono (Icc_subset_Icc_left hra)).intervalIntegrable_of_Icc haq)
  have hmarked (lowSecond : Bool) : markedWork lowSecond r a + markedWork lowSecond a q = markedWork lowSecond r q :=
    ownershipMarkedPacketWork_add_adjacent hra haq _ (continuousOn_floorTransportSource test lowSecond c hc) hF
  have hwork (v w : ℝ) : work v w = (∫ t in v..w, raw t) - (markedWork false v w + markedWork true v w) := rfl
  rw [hwork a q, hwork r q, hwork r a]
  linarith only [hadd, hmarked false, hmarked true]

private noncomputable def PeriodicRetainedTransitionTest.floorTransportLocalizationErrorSource
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (M : ℝ) (lowSecond : Bool) (c : WaveVector → ComplexVelocity) : PhysicalPeriodicSource :=
  if test.second then 0 else
    periodicFloorHighResidualSourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound (!lowSecond) test.selector c

/-- Replace the high input of the transport source by its localized
    section. The low input and the output receiver use the original cuts. -/
noncomputable def PeriodicRetainedTransitionTest.floorTransportLocalizedSource
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (M : ℝ) (lowSecond : Bool) (c : WaveVector → ComplexVelocity) : PhysicalPeriodicSource :=
  test.floorTransportSource M lowSecond c - test.floorTransportLocalizationErrorSource M lowSecond c

private theorem floorTransportLocalizedSource_highFirst_eq_zero
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (M : ℝ) (c : WaveVector → ComplexVelocity) (hsecond : test.second = false) :
    test.floorTransportLocalizedSource M true c = 0 := by
  simp only [PeriodicRetainedTransitionTest.floorTransportLocalizedSource, PeriodicRetainedTransitionTest.floorTransportSource,
    PeriodicRetainedTransitionTest.floorTransportLocalizationErrorSource, periodicFloorHighResidualSourceTest,
    floorTransportInputPairs, floorTransportInputModes, hsecond, Bool.not_true, Bool.false_eq_true, if_false, if_true, sub_self]

set_option maxHeartbeats 1400000 in
/-- The localized packet coefficient is the trilinear form with its
    high input passed through the Leray-localized section map. -/
theorem PeriodicRetainedTransitionTest.inner_floorTransportLocalizedSource_physicalSourcePacketAtom
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (M : ℝ) (lowSecond : Bool) (c : WaveVector → ComplexVelocity) (z : OwnershipSpatialSourceIndex) :
    let D := retainedRegistryInputModes N E
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let U := periodicSolenoidalSectionLinear E test.zeroNotMem
    let V := periodicLocalizedSectionLinear E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
    let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d
    let lo := ownershipInverseGradientPacket (D.filter (fun n => frequencyMagnitude n ≤ M))
      (if lowSecond then z.2 else z.1)
    let hi := ownershipInverseGradientPacket (D.filter (fun n => M < frequencyMagnitude n))
      (if lowSecond then z.1 else z.2)
    ⟪test.floorTransportLocalizedSource M lowSecond c, physicalSourcePacketAtom z⟫_ℂ =
      if lowSecond then
        if test.second then periodicDyadicConvectionAnalysisSum test.shells ![V hi, U lo, v] test.selector else 0
      else
        if test.second then 0 else periodicDyadicConvectionAnalysisSum test.shells ![U lo, V hi, v] test.selector := by
  intro D d U V v lo hi
  let residual := U - V
  let pair (lowSecond : Bool) (A B : (WaveVector → ComplexVelocity) →ₗ[ℂ] (Fin 3 → PeriodicMeanZeroL2)) :=
    ⟪finitePeriodicSourceTest 1 (floorTransportInputPairs N E M lowSecond)
      (periodicSectionSourceKernel test.shells A B v test.selector), physicalSourcePacketAtom z⟫_ℂ
  let run (x y : Fin 3 → PeriodicMeanZeroL2) := periodicDyadicConvectionAnalysisSum test.shells ![x, y, v] test.selector
  let Dₗ := floorTransportInputModes N E M true
  let Dₕ := floorTransportInputModes N E M false
  have hpair₁ (A B : (WaveVector → ComplexVelocity) →ₗ[ℂ] (Fin 3 → PeriodicMeanZeroL2)) :
      pair false A B = run (A (ownershipInverseGradientPacket Dₗ z.1)) (B (ownershipInverseGradientPacket Dₕ z.2)) :=
    inner_finiteSectionSourceTest_physicalSourcePacketAtom test.shells Dₗ Dₕ A B v
      test.selector test.selectorMeasurable test.selectorBound z
  have hpair₂ (A B : (WaveVector → ComplexVelocity) →ₗ[ℂ] (Fin 3 → PeriodicMeanZeroL2)) :
      pair true A B = run (A (ownershipInverseGradientPacket Dₕ z.1)) (B (ownershipInverseGradientPacket Dₗ z.2)) :=
    inner_finiteSectionSourceTest_physicalSourcePacketAtom test.shells Dₕ Dₗ A B v
      test.selector test.selectorMeasurable test.selectorBound z
  have hsum (w : WaveVector → ComplexVelocity) : V w + residual w = U w := by
    simp [residual]
  cases lowSecond <;> cases hsecond : test.second
  · simp only [PeriodicRetainedTransitionTest.floorTransportLocalizedSource, PeriodicRetainedTransitionTest.floorTransportSource,
      PeriodicRetainedTransitionTest.floorTransportLocalizationErrorSource, periodicFloorHighResidualSourceTest,
      floorTransportInputPairs, floorTransportInputModes, hsecond,
      Bool.not_false, Bool.false_eq_true, if_false, if_true, inner_sub_left]
    change pair false U U - pair false U residual = run (U lo) (V hi)
    rw [hpair₁, hpair₁]
    change run (U lo) (U hi) - run (U lo) (residual hi) = run (U lo) (V hi)
    have h := (congrArg (run (U lo)) (hsum hi)).symm.trans
      (periodicDyadicConvectionAnalysisSum_add_second test.shells (U lo) (V hi) (residual hi) v
        test.selector test.selectorMeasurable test.selectorBound)
    exact sub_eq_iff_eq_add.mpr h
  · simp only [PeriodicRetainedTransitionTest.floorTransportLocalizedSource, PeriodicRetainedTransitionTest.floorTransportSource,
      PeriodicRetainedTransitionTest.floorTransportLocalizationErrorSource, hsecond,
      Bool.false_eq_true, if_false, if_true, sub_zero, inner_zero_left]
  · simp only [floorTransportLocalizedSource_highFirst_eq_zero test M c hsecond,
      inner_zero_left, Bool.false_eq_true, if_false, if_true]
  · simp only [PeriodicRetainedTransitionTest.floorTransportLocalizedSource, PeriodicRetainedTransitionTest.floorTransportSource,
      PeriodicRetainedTransitionTest.floorTransportLocalizationErrorSource, hsecond, if_true, sub_zero, inner_sub_left]
    change pair true U U - pair true residual U = run (V hi) (U lo)
    rw [hpair₂, hpair₂]
    change run (U hi) (U lo) - run (residual hi) (U lo) = run (V hi) (U lo)
    have h := (congrArg (fun x => run x (U lo)) (hsum hi)).symm.trans
      (periodicDyadicConvectionAnalysisSum_add_first test.shells (V hi) (residual hi) (U lo) v
        test.selector test.selectorMeasurable test.selectorBound)
    exact sub_eq_iff_eq_add.mpr h

noncomputable def PeriodicRetainedTransitionTest.floorTransportLocalizedMarkedWorkInPlacement
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (M a q : ℝ) (packets : Finset OwnershipSpatialSourceIndex) (markedHigh : Finset OwnershipInputPacketIndex)
    (lowSecond : Bool) : ℝ :=
  ownershipMarkedPacketWork a q (floorTransportMarkedPairs packets markedHigh lowSecond)
    (fun t => test.floorTransportLocalizedSource M lowSecond (velocityFourierCoeff (fun x => u (x, t))))
    (normalizedFourierSourceAt hu zero_lt_one 0)

/-- The localized marked transport contribution summed over the two
    placements of the low input. -/
noncomputable def PeriodicRetainedTransitionTest.floorTransportLocalizedMarkedWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (M a q : ℝ) (packets : Finset OwnershipSpatialSourceIndex) (markedHigh : Finset OwnershipInputPacketIndex) : ℝ :=
  test.floorTransportLocalizedMarkedWorkInPlacement hu M a q packets markedHigh false +
    test.floorTransportLocalizedMarkedWorkInPlacement hu M a q packets markedHigh true

theorem PeriodicRetainedTransitionTest.abs_floorTransportResidualWork_sub_unmarked_sub_localizedMarkedWork_le
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (M a q ε : ℝ) (packets : Finset OwnershipSpatialSourceIndex) (markedHigh : Finset OwnershipInputPacketIndex)
    (hbound : ∀ lowSecond, |test.floorTransportMarkedWorkInPlacement hu M a q packets markedHigh lowSecond -
      test.floorTransportLocalizedMarkedWorkInPlacement hu M a q packets markedHigh lowSecond| ≤ ε) :
    |test.floorTransportResidualWork M u a q - test.floorTransportUnmarkedWork hu M a q packets markedHigh -
      test.floorTransportLocalizedMarkedWork hu M a q packets markedHigh| ≤ 2 * ε := by
  rw [floorTransportUnmarkedWork, sub_sub_cancel]
  let x (lowSecond : Bool) := test.floorTransportMarkedWorkInPlacement hu M a q packets markedHigh lowSecond
  let y (lowSecond : Bool) := test.floorTransportLocalizedMarkedWorkInPlacement hu M a q packets markedHigh lowSecond
  change |x false + x true - (y false + y true)| ≤ _
  rw [show x false + x true - (y false + y true) = (x false - y false) + (x true - y true) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (hbound false) (hbound true)).trans_eq (by ring))

theorem PeriodicRetainedTransitionTest.floorTransportLocalizedMarkedWorkInPlacement_true_eq_zero
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (M a q : ℝ) (packets : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex)
    (hsecond : test.second = false) :
    test.floorTransportLocalizedMarkedWorkInPlacement hu M a q packets marked true = 0 := by
  simp only [floorTransportLocalizedMarkedWorkInPlacement, ownershipMarkedPacketWork,
    floorTransportLocalizedSource_highFirst_eq_zero test M _ hsecond, map_zero, lp.coeFn_zero,
    Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, Complex.zero_re, intervalIntegral.integral_zero]

set_option maxHeartbeats 1000000 in
/-- Uniform retention controls replacement of the marked high inputs
    by their localized sections in both transport placements. -/
theorem SolvesOn.exists_floorTransportMarkedLocalization_bound
    {T ν s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hs : s < T) (N : ℕ)
    (J : Finset OwnershipSpatialSourceIndex) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {K : Finset ℤ} {E : Finset WaveVector} {L M : ℝ}
      (test : PeriodicRetainedTransitionTest K N E L) (marked : Finset OwnershipInputPacketIndex),
      test.RetainsAboveFloorInputs M δ marked → ∀ lowSecond,
      ∀ {a q : ℝ}, 0 ≤ a → a ≤ q → q ≤ s →
        |test.floorTransportMarkedWorkInPlacement hu M a q J marked lowSecond -
          test.floorTransportLocalizedMarkedWorkInPlacement hu M a q J marked lowSecond| ≤ ε := by
  classical
  obtain ⟨C, hC, hcoeff⟩ := exists_norm_inner_periodicFloorHighResidualSourceTest_le_of_retention N
  let U := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  obtain ⟨B, hB, hpacket⟩ := exists_uniform_norm_inverseGradientPacket_cuts U
    (zero_notMem_annularCutoffModes _) (ownershipRegistryInputLabels J)
  obtain ⟨V₀, hV₀, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let V := V₀ * Real.sqrt (cellEnergy 0 u₀)
  have hV : 0 ≤ V := mul_nonneg hV₀ (Real.sqrt_nonneg _)
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hF : ContinuousOn F (Icc 0 s) := hu.continuousOn_physicalPeriodicSource hs
  obtain ⟨F₀, hF₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  let Fmax := max 1 F₀
  have hFmax : 0 ≤ Fmax := zero_le_one.trans (le_max_left _ _)
  let weight := (J.card : ℝ) * (C * B * V) * Fmax
  have hweight : 0 ≤ weight := by dsimp only [weight]; positivity
  let δ := ε / (1 + weight * max 0 s)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro K E L M test marked hretain lowSecond a q ha haq hqs
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let raw (t : ℝ) := test.floorTransportSource M lowSecond (c t)
  let G (t : ℝ) := test.floorTransportLocalizationErrorSource M lowSecond (c t)
  let selected := floorTransportMarkedPairs J marked lowSecond
  let W (t : ℝ) := (∑ z ∈ selected, ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc a q) :=
    (hu.continuousOn_velocityFourierCoeff (hqs.trans_lt hs) n).mono (Icc_subset_Icc_left ha)
  have hraw : ContinuousOn raw (Icc a q) := continuousOn_floorTransportSource test lowSecond c hc
  have hG : ContinuousOn G (Icc a q) := by
    cases hsecond : test.second
    · simpa only [G, PeriodicRetainedTransitionTest.floorTransportLocalizationErrorSource, hsecond, Bool.false_eq_true, if_false] using
        continuousOn_periodicFloorHighResidualSourceTest M test.shells N E test.zeroNotMem test.mask
          test.maskMeasurable test.maskBound (!lowSecond) test.selector test.selectorMeasurable test.selectorBound c hc
    · simpa only [G, PeriodicRetainedTransitionTest.floorTransportLocalizationErrorSource, hsecond, if_true] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : PhysicalPeriodicSource)) (Icc a q))
  have hW : ContinuousOn W (Icc a q) := by
    apply Complex.continuous_re.comp_continuousOn
    apply continuousOn_finset_sum
    intro z _
    simp only [physicalSourcePacketAnalysis_apply]
    exact (continuousOn_const.inner hG).inner (continuousOn_const.inner (hF.mono (Icc_subset_Icc ha hqs)))
  have hpair (t : ℝ) (ht : t ∈ Icc a q) (z : OwnershipSpatialSourceIndex) (hz : z ∈ selected) :
      ‖physicalSourcePacketAnalysis (G t) z‖ ≤ C * B * V * δ := by
    by_cases hsecond : test.second = true
    · simp only [G, PeriodicRetainedTransitionTest.floorTransportLocalizationErrorSource, hsecond, if_true,
        map_zero, lp.coeFn_zero, Pi.zero_apply, norm_zero]
      positivity
    obtain ⟨hzJ, hzmark⟩ := Finset.mem_filter.mp hz
    let D := retainedRegistryInputModes N E
    let DL := floorTransportInputModes N E M true
    have htreg : t ∈ Ico 0 T := ⟨ha.trans ht.1, ht.2.trans_lt (hqs.trans_lt hs)⟩
    have hDE : D ⊆ E := Finset.filter_subset _ _
    have hDL : DL ⊆ D := Finset.filter_subset _ _
    have hzlow : (if !lowSecond then z.1 else z.2) ∈ ownershipRegistryInputLabels J := by
      cases lowSecond
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hzJ)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hzJ)
    have hhigh : (if !lowSecond then z.2 else z.1) ∈ marked := by
      cases lowSecond <;> exact hzmark
    have hlow := hpacket E test.zeroNotMem DL (hDL.trans (retainedRegistryInputModes_subset_cutoff N E test.zeroNotMem))
      (hDL.trans hDE) _ hzlow
    have hv (i : Fin 3) : ‖periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
        (fun n => if n ∈ D then c t n else 0) i‖ ≤ V :=
      hloc K E test.zeroNotMem test.sectionCovered test.mask test.maskMeasurable test.maskBound test.maskSupported
        _ _ (Real.sqrt_nonneg _) (fun j => hu.norm_cutSolenoidalSection_le_initial hν htreg D E test.zeroNotMem hDE j) i
    have htransport : G t = periodicFloorHighResidualSourceTest M test.shells N E test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound (!lowSecond) test.selector (c t) := by
      simp only [G, PeriodicRetainedTransitionTest.floorTransportLocalizationErrorSource, hsecond, Bool.false_eq_true, if_false]
    rw [htransport, physicalSourcePacketAnalysis_apply, ← inner_conj_symm, Complex.norm_conj]
    exact hcoeff M M test.shells E test.zeroNotMem (fun k hk => (test.shellsBelow k hk).le)
      test.mask test.maskMeasurable test.maskBound (!lowSecond) test.selector test.selectorMeasurable test.selectorBound
      (c t) z B V δ hB hV hδ.le hlow hv (hretain _ hhigh)
  have hpoint (t : ℝ) (ht : t ∈ Icc a q) : |W t| ≤ δ * weight := by
    have hc : (selected.card : ℝ) ≤ J.card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hnormF (z : OwnershipSpatialSourceIndex) : ‖physicalSourcePacketAnalysis (F t) z‖ ≤ Fmax :=
      ((lp.norm_apply_le_norm (by norm_num) (physicalSourcePacketAnalysis (F t)) z).trans_eq
        (LinearIsometry.norm_map physicalSourcePacketAnalysis (F t))).trans
        ((hF₀ t ⟨ha.trans ht.1, ht.2.trans hqs⟩).trans (le_max_right _ _))
    dsimp only [W]
    calc
      _ ≤ ∑ z ∈ selected, ‖⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ‖ :=
        (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
      _ ≤ ∑ z ∈ selected, (C * B * V * δ) * Fmax := Finset.sum_le_sum fun z hz =>
        (norm_inner_le_norm _ _).trans (mul_le_mul (hpair t ht z hz) (hnormF z) (norm_nonneg _) (by positivity))
      _ = (selected.card : ℝ) * ((C * B * V * δ) * Fmax) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (J.card : ℝ) * ((C * B * V * δ) * Fmax) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by dsimp only [weight]; ring
  change |ownershipMarkedPacketWork a q selected raw F -
    ownershipMarkedPacketWork a q selected (fun t => raw t - G t) F| ≤ ε
  rw [ownershipMarkedPacketWork_sub_left haq selected hraw hG (hF.mono (Icc_subset_Icc ha hqs)), sub_sub_cancel]
  change |∫ t in a..q, W t| ≤ ε
  have htime : q - a ≤ max 0 s := (sub_le_self q ha).trans (hqs.trans (le_max_right _ _))
  calc
    _ ≤ ∫ t in a..q, |W t| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := W) haq
    _ ≤ ∫ _ in a..q, δ * weight := intervalIntegral.integral_mono_on haq
      (hW.abs.intervalIntegrable_of_Icc haq) intervalIntegrable_const hpoint
    _ = (q - a) * (δ * weight) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ max 0 s * (δ * weight) := mul_le_mul_of_nonneg_right htime (mul_nonneg hδ.le hweight)
    _ ≤ δ * (1 + weight * max 0 s) := by
      rw [show max 0 s * (δ * weight) = δ * (weight * max 0 s) by ring]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hδ.le
    _ = ε := div_mul_cancel₀ _ (by positivity)

theorem SolvesOn.exists_floorTransportMarkedResidualWork_bound
    {T ν s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hs : s < T) (N : ℕ)
    (J : Finset OwnershipSpatialSourceIndex) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {K : Finset ℤ} {E : Finset WaveVector} {L M : ℝ}
      (test : PeriodicRetainedTransitionTest K N E L) (marked : Finset OwnershipInputPacketIndex),
      test.RetainsAboveFloorInputs M δ marked → test.second = false →
      ∀ {a q : ℝ}, 0 ≤ a → a ≤ q → q ≤ s →
        |test.floorTransportMarkedWorkInPlacement hu M a q J marked true| ≤ ε := by
  obtain ⟨δ, hδ, hbound⟩ := hu.exists_floorTransportMarkedLocalization_bound hν hs N J hε
  refine ⟨δ, hδ, ?_⟩
  intro K E L M test marked hretain hsecond a q ha haq hqs
  simpa only [test.floorTransportLocalizedMarkedWorkInPlacement_true_eq_zero hu M a q J marked hsecond, sub_zero] using
    hbound test marked hretain true ha haq hqs

/-- A first hit of the signed floor transport supplies an interaction
    bundle from one low-input placement and an earlier high-input cluster. -/
def PeriodicRetainedTransitionTest.FloorTransportCrossing
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (M r q charge bound gap frontier : ℝ) (packets : Finset OwnershipSpatialSourceIndex)
    (records : Finset (Finset OwnershipInputPacketIndex × ℝ))
    (markedHigh : Finset OwnershipInputPacketIndex := ∅) : Prop :=
  let Dₗ := (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ M)
  let Dₕ := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
  ∃ t ∈ Ioo r q, |test.floorTransportUnmarkedWork hu M r t packets markedHigh| = charge ∧
    (∀ v ∈ Ico r t, |test.floorTransportUnmarkedWork hu M r v packets markedHigh| < charge) ∧
    ∃ lowSecond : Bool, ∃ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2 ∈ packets ∧
        (ownershipInputPacketModes (if lowSecond then z.2.2 else z.2.1) ∩ Dₗ).Nonempty ∧
        (ownershipInputPacketModes (if lowSecond then z.2.1 else z.2.2) ∩ Dₕ).Nonempty ∧
        (if lowSecond then z.2.1 else z.2.2) ∉ markedHigh) ∧
      (charge / 2 / (2 * bound * Real.sqrt (t - r))) ^ 2 ≤
        (∑ z ∈ Q, ‖∫ v in Ioc r t, ⟪ownershipInteractionPacketAtom (r := r) (s := t) z v,
          normalizedFourierSourceAt hu zero_lt_one 0 v⟫_ℂ‖ ^ 2) ∧
      ∃ P ⊆ ownershipRegistryInputLabels packets, P.Nonempty ∧
        (∀ j ∈ P, (ownershipInputPacketModes j ∩ Dₕ).Nonempty ∧ j ∉ markedHigh) ∧
        (∃ v ∈ Ioc r (t - gap), 3 * frontier ≤ hu.ownershipInputClusterPower P v) ∧
        (r ≤ t - gap ∧ frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ v ∈ Ioc r (t - gap), (P, v) ∈ records)

set_option maxHeartbeats 3800000 in
/-- A common packet list and first-hit registry handle a charged transport
    test on the block. The packet in the high input slot gives the earlier
    cluster, with its time gap controlled by the physical gradient budget. -/
theorem SolvesOn.exists_retainedTransition_floorTransport_crossing_registry
    {T ν r s charge : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hcharge : 0 < charge) (N : ℕ) :
    ∃ bound > (0 : ℝ), bound = hu.floorTransportTestConstant * periodicDyadicScale (N : ℤ) ^ 5 ∧
      ∃ gap > (0 : ℝ), ∃ frontier > (0 : ℝ), frontier = recurrentInputRegistryFrontier u r s (charge / 2) bound / 3 ∧
      ∃ J : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
      (∀ e ∈ records, e.1 ⊆ U ∧ e.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower e.1 e.2 = frontier ∧
        ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < frontier) ∧
      (∀ P ⊆ U, ∀ v ∈ Ioc r s, hu.ownershipInputClusterPower P r < frontier → frontier ≤ hu.ownershipInputClusterPower P v →
        ∃ w ∈ Ioc r v, (P, w) ∈ records) ∧
      ∀ {K : Finset ℤ} {E : Finset WaveVector} {L M : ℝ} (test : PeriodicRetainedTransitionTest K N E L),
        (∀ k ∈ K, M ≤ periodicDyadicScale k) → ∀ (markedHigh : Finset OwnershipInputPacketIndex) {q},
          q ∈ Ioc r s → charge < |test.floorTransportUnmarkedWork hu M r q J markedHigh| →
          test.FloorTransportCrossing hu M r q charge bound gap frontier J records markedHigh := by
  classical
  let B := hu.floorTransportTestConstant * periodicDyadicScale (N : ℤ) ^ 5
  have hB : 0 < B := mul_pos (hu.floorTransportTestConstant_pos hν) (pow_pos (periodicDyadicScale_pos _) 5)
  have htest : ∀ {K : Finset ℤ} {E : Finset WaveVector} {L M t : ℝ}
      (test : PeriodicRetainedTransitionTest K N E L), t ∈ Ico 0 T → ∀ lowSecond,
      ‖test.floorTransportSource M lowSecond (velocityFourierCoeff (fun x => u (x, t)))‖ ≤ B := by
    intro K E L M t test ht lowSecond
    simpa only [B, floorTransportTestConstant, dif_pos hν] using
      (Classical.choose_spec (hu.exists_uniform_floorTransportSource_bound_pow hν)).2
        N (M := M) test ht lowSecond
  let U := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  have hhalf := half_pos hcharge
  obtain ⟨J, hpackets⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry_of_unmarked_charge_on_inputs hs hhalf hB U
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr))
  let cap := max 1 W
  have hcap : 0 < cap := zero_lt_one.trans_le (le_max_left _ _)
  let gradient (t : ℝ) := cellIntegral 0 (gradientSquared (fun x => u (x, t)))
  let budget := charge / 2 + ∫ t in Ioc r s, gradient t
  have hgradient (t : ℝ) : 0 ≤ gradient t := integral_nonneg (gradientSquared_nonneg _)
  have hgradInt : IntegrableOn gradient (Ioc r s) :=
    (hu.integrableOn_slice_gradientSquared hs 0).mono_set fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩
  have hbudget : 0 < budget := add_pos_of_pos_of_nonneg hhalf (integral_nonneg hgradient)
  have hgrad (t : ℝ) (ht : t ∈ Icc r s) : gradient t ≤ cap := by
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have hreg : physicalTime 1 0 t ∈ Ico 0 T := by
      rw [hclock]
      exact ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
    have hnorm := hW t ht
    rw [normalizedFourierSourceAt, dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, hclock] at hnorm
    exact hnorm.trans (le_max_right _ _)
  let d := charge / 2 / (2 * B * Real.sqrt (s - r))
  let gap := d ^ 2 / (4 * cap ^ 2)
  let frontier := (d ^ 2 / (2 * budget)) / 3
  have hd : 0 < d := div_pos hhalf (by have := Real.sqrt_pos.mpr (sub_pos.mpr hrs); positivity)
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  have hfrontier : 0 < frontier := by dsimp only [frontier]; positivity
  obtain ⟨records, hcard, hrec, hfind⟩ :=
    hu.exists_finite_input_cluster_crossing_registry (frontier := frontier) hr hs (ownershipRegistryInputLabels J)
  refine ⟨B, hB, rfl, gap, hgap, frontier, hfrontier, rfl, J, records, hcard, hrec, hfind, ?_⟩
  intro K E L M test hKM markedHigh q hq hbad
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let G (lowSecond : Bool) (t : ℝ) := test.floorTransportSource M lowSecond (c t)
  let pairing (lowSecond : Bool) (t : ℝ) := (⟪G lowSecond t, F t⟫_ℂ).re
  let work (lowSecond : Bool) (t : ℝ) := ∫ v in r..t, pairing lowSecond v
  let spent (lowSecond : Bool) (t : ℝ) :=
    ownershipMarkedPacketWork r t (floorTransportMarkedPairs J markedHigh lowSecond) (G lowSecond) F
  let unmarked (lowSecond : Bool) (t : ℝ) := work lowSecond t - spent lowSecond t
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc 0 s) := hu.continuousOn_velocityFourierCoeff hs n
  have hG (lowSecond : Bool) : ContinuousOn (G lowSecond) (Icc 0 s) := continuousOn_floorTransportSource test lowSecond c hc
  have hF : ContinuousOn F (Icc 0 s) := hu.continuousOn_physicalPeriodicSource hs
  have hraw : ContinuousOn (test.floorTransportResidualWork M u r) (Icc r q) := by
    have hcont := Complex.continuous_re.comp_continuousOn ((continuousOn_floorTransport_terms test M c hc).1.mono
      (Icc_subset_Icc hr hq.2))
    simpa only [PeriodicRetainedTransitionTest.floorTransportResidualWork, uIcc_of_le hq.1.le, c] using
      intervalIntegral.continuousOn_primitive_interval' (hcont.intervalIntegrable_of_Icc (μ := volume) hq.1.le)
        (left_mem_uIcc : r ∈ uIcc r q)
  have hspent (lowSecond : Bool) : ContinuousOn (spent lowSecond) (Icc r q) := by
    have hcont : ContinuousOn (fun v => (∑ z ∈ floorTransportMarkedPairs J markedHigh lowSecond,
        ⟪physicalSourcePacketAnalysis (G lowSecond v) z, physicalSourcePacketAnalysis (F v) z⟫_ℂ).re) (Icc 0 s) := by
      apply Complex.continuous_re.comp_continuousOn
      apply continuousOn_finset_sum
      intro z _
      simp only [physicalSourcePacketAnalysis_apply]
      exact (continuousOn_const.inner (hG lowSecond)).inner (continuousOn_const.inner hF)
    simpa only [spent, ownershipMarkedPacketWork, uIcc_of_le hq.1.le] using
      intervalIntegral.continuousOn_primitive_interval'
        ((hcont.mono (Icc_subset_Icc hr hq.2)).intervalIntegrable_of_Icc (μ := volume) hq.1.le)
        (left_mem_uIcc : r ∈ uIcc r q)
  have hrun : ContinuousOn (fun t => test.floorTransportUnmarkedWork hu M r t J markedHigh) (Icc r q) := by
    exact hraw.sub ((hspent false).add (hspent true))
  have hreset : |test.floorTransportUnmarkedWork hu M r r J markedHigh| < charge := by
    simpa only [PeriodicRetainedTransitionTest.floorTransportUnmarkedWork_reset, abs_zero] using hcharge
  obtain ⟨t, ht, hhit, hfirst⟩ := exists_first_crossing hq.1.le hrun.abs hreset hbad.le
  have htq : t < q := ht.2.lt_of_ne (fun h => hbad.ne (h ▸ hhit.symm))
  have hts : t ∈ Ioc r s := ⟨ht.1, ht.2.trans hq.2⟩
  have hint (lowSecond : Bool) : IntervalIntegrable (pairing lowSecond) volume r t :=
    (Complex.continuous_re.comp_continuousOn (((hG lowSecond).inner hF).mono (Icc_subset_Icc hr hts.2))).intervalIntegrable_of_Icc ht.1.le
  have hsplitRaw : work false t + work true t = test.floorTransportResidualWork M u r t := by
    change (∫ v in r..t, pairing false v) + (∫ v in r..t, pairing true v) = _
    rw [← intervalIntegral.integral_add (hint false) (hint true)]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le ht.1.le] at hv
    simpa only [Complex.add_re, pairing, G, F, c] using congrArg Complex.re
      (hu.floorTransportSource_pairing_eq_residual (M := M) ⟨hr.trans hv.1, hv.2.trans_lt (hts.2.trans_lt hs)⟩ test hKM)
  have hsplit : unmarked false t + unmarked true t =
      test.floorTransportUnmarkedWork hu M r t J markedHigh := by
    change (work false t - spent false t) + (work true t - spent true t) =
      test.floorTransportResidualWork M u r t - (spent false t + spent true t)
    rw [← hsplitRaw]
    ring
  obtain ⟨lowSecond, hlowSecond⟩ : ∃ lowSecond, charge / 2 ≤ |unmarked lowSecond t| := by
    by_cases h : charge / 2 ≤ |unmarked false t|
    · exact ⟨false, h⟩
    · refine ⟨true, ?_⟩
      have htriangle := abs_add_le (unmarked false t) (unmarked true t)
      rw [hsplit, hhit] at htriangle
      linarith only [htriangle, lt_of_not_ge h]
  have hD (low : Bool) : floorTransportInputModes N E M low ⊆ U :=
    (Finset.filter_subset _ _).trans (retainedRegistryInputModes_subset_cutoff N E test.zeroNotMem)
  obtain ⟨Q, hQ, hmass⟩ := hpackets (floorTransportInputModes N E M (!lowSecond)) (floorTransportInputModes N E M lowSecond)
    (hD _) (hD _) (floorTransportInputPairs N E M lowSecond) (fun _ hz => mem_floorTransportInputPairs.mp hz)
    (floorTransportMarkedPairs J markedHigh lowSecond) (G lowSecond) (hG lowSecond) hr hts le_rfl
    (fun v hv => htest test ⟨hr.trans hv.1.le, hv.2.trans_lt (hts.2.trans_lt hs)⟩ lowSecond)
    (fun _ _ z hz => floorTransportSource_repr_eq_zero test lowSecond _ z hz) hlowSecond
  let low (z : OwnershipInteractionPacketIndex) := if lowSecond then z.2.2 else z.2.1
  let high (z : OwnershipInteractionPacketIndex) := if lowSecond then z.2.1 else z.2.2
  let P := Q.image high
  let O := Q.image low
  have hfresh (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) : high z ∉ markedHigh := by
    intro hm
    exact (hQ z hz).2.1 (Finset.mem_filter.mpr ⟨(hQ z hz).1, hm⟩)
  have hlow (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) :
      (ownershipInputPacketModes (low z) ∩ (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ M)).Nonempty := by
    cases hb : lowSecond
    · simpa only [low, floorTransportInputModes, hb, Bool.not_false, Bool.false_eq_true, if_false, if_true] using (hQ z hz).2.2.1
    · simpa only [low, floorTransportInputModes, hb, if_true] using (hQ z hz).2.2.2
  have hhigh (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) :
      (ownershipInputPacketModes (high z) ∩ (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)).Nonempty := by
    cases hb : lowSecond
    · simpa only [high, floorTransportInputModes, hb, Bool.false_eq_true, if_false] using (hQ z hz).2.2.2
    · simpa only [high, floorTransportInputModes, hb, Bool.not_true, Bool.false_eq_true, if_false, if_true] using (hQ z hz).2.2.1
  have hP : P ⊆ ownershipRegistryInputLabels J := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    have hzJ := (hQ z hz).1
    cases hb : lowSecond
    · simpa only [high, hb, Bool.false_eq_true, if_false] using
        (Finset.mem_union_right (J.image Prod.fst) (Finset.mem_image_of_mem Prod.snd hzJ) : z.2.2 ∈ ownershipRegistryInputLabels J)
    · simpa only [high, hb, if_true] using
        (Finset.mem_union_left (J.image Prod.snd) (Finset.mem_image_of_mem Prod.fst hzJ) : z.2.1 ∈ ownershipRegistryInputLabels J)
  have hd' : d ≤ charge / 2 / (2 * B * Real.sqrt (t - r)) :=
    div_le_div_of_nonneg_left hhalf.le (by have := Real.sqrt_pos.mpr (sub_pos.mpr ht.1); positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right hts.2 r)) (by positivity))
  have hmass' := (pow_le_pow_left₀ hd.le hd' 2).trans hmass
  have hopp : (∫ v in Ioc r t, hu.ownershipInputClusterPower O v) ≤ budget := calc
    _ ≤ ∫ v in Ioc r t, gradient v := hu.integral_ownershipInputClusterPower_le_gradient hr (hts.2.trans_lt hs) O 0
    _ ≤ ∫ v in Ioc r s, gradient v := setIntegral_mono_set hgradInt (ae_of_all _ hgradient) (.of_forall (Ioc_subset_Ioc_right hts.2))
    _ ≤ budget := le_add_of_nonneg_left hhalf.le
  have hQO (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) :
      (if !lowSecond then z.2.1 else z.2.2) ∈ O := by
    have h := Finset.mem_image_of_mem low hz
    cases lowSecond <;> exact h
  have hQP (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) :
      (if !lowSecond then z.2.2 else z.2.1) ∈ P := by
    have h := Finset.mem_image_of_mem high hz
    cases lowSecond <;> exact h
  obtain ⟨v, hv, hpower⟩ :=
    hu.exists_earlier_ownership_residual_input_power_with_gap hr hts hs hd hcap hbudget Q O P (!lowSecond) hQO hQP hgrad hopp hmass'
  have hpower₃ : 3 * frontier ≤ hu.ownershipInputClusterPower P v := by
    rw [show 3 * frontier = d ^ 2 / (2 * budget) by dsimp only [frontier]; ring]
    exact hpower
  have hlevel : frontier ≤ hu.ownershipInputClusterPower P v :=
    (le_mul_of_one_le_left hfrontier.le (by norm_num)).trans hpower₃
  have hne : P.Nonempty := by
    by_contra! h
    rw [h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hlevel
    exact hfrontier.not_ge hlevel
  refine ⟨t, ⟨ht.1, htq⟩, hhit, hfirst, lowSecond, Q, (fun z hz => ⟨(hQ z hz).1, hlow z hz, hhigh z hz, hfresh z hz⟩), hmass,
    P, hP, hne, ?_, ⟨v, hv, hpower₃⟩, ?_⟩
  · intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨hhigh z hz, hfresh z hz⟩
  · by_cases hreset : frontier ≤ hu.ownershipInputClusterPower P r
    · exact Or.inl ⟨hv.1.le.trans hv.2, hreset⟩
    · obtain ⟨v', hv', hrecord⟩ := hfind P hP v ⟨hv.1, hv.2.trans ((sub_le_self _ hgap.le).trans hts.2)⟩
        (lt_of_not_ge hreset) hlevel
      exact Or.inr ⟨v', ⟨hv'.1, hv'.2.trans hv.2⟩, hrecord⟩

/-- The transport tests on a regular block share these packets and earlier
    high-input records before the queue chooses its masks. -/
structure RetainedFloorTransportRegistry {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (r s charge : ℝ) (N : ℕ) where
  charge_pos : 0 < charge
  bound : ℝ
  bound_pos : 0 < bound
  bound_eq : bound = hu.floorTransportTestConstant * periodicDyadicScale (N : ℤ) ^ 5
  gap : ℝ
  gap_pos : 0 < gap
  frontier : ℝ
  frontier_pos : 0 < frontier
  frontier_eq : frontier = recurrentInputRegistryFrontier u r s (charge / 2) bound / 3
  packets : Finset OwnershipSpatialSourceIndex
  records : Finset (Finset OwnershipInputPacketIndex × ℝ)
  records_card : records.card ≤ 2 ^ (ownershipRegistryInputLabels packets).card
  records_first : ∀ x ∈ records, x.1 ⊆ ownershipRegistryInputLabels packets ∧ x.2 ∈ Ioc r s ∧
    hu.ownershipInputClusterPower x.1 x.2 = frontier ∧ ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier
  record_of : ∀ P ⊆ ownershipRegistryInputLabels packets, ∀ v ∈ Ioc r s,
    hu.ownershipInputClusterPower P r < frontier → frontier ≤ hu.ownershipInputClusterPower P v →
    ∃ w ∈ Ioc r v, (P, w) ∈ records
  first_unmarked_crossing : ∀ {K : Finset ℤ} {E : Finset WaveVector} {L M : ℝ} (test : PeriodicRetainedTransitionTest K N E L),
    (∀ k ∈ K, M ≤ periodicDyadicScale k) → ∀ (markedHigh : Finset OwnershipInputPacketIndex) {q}, q ∈ Ioc r s →
      charge < |test.floorTransportUnmarkedWork hu M r q packets markedHigh| →
      test.FloorTransportCrossing hu M r q charge bound gap frontier packets records markedHigh

theorem RetainedFloorTransportRegistry.first_crossing
    {T ν r s charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorTransportRegistry hu r s charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L M : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k) {q : ℝ} (hq : q ∈ Ioc r s)
    (hbad : charge < |test.floorTransportResidualWork M u r q|) :
    test.FloorTransportCrossing hu M r q charge registry.bound registry.gap registry.frontier registry.packets registry.records :=
  registry.first_unmarked_crossing test hKM ∅ hq (by simpa only [test.floorTransportUnmarkedWork_empty] using hbad)

theorem SolvesOn.exists_retainedFloorTransportRegistry
    {T ν r s charge : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hcharge : 0 < charge) (N : ℕ) : Nonempty (RetainedFloorTransportRegistry hu r s charge N) := by
  obtain ⟨B, hB, hBeq, gap, hgap, frontier, hfrontier, hfrontierEq, J, records, hcard, hfirst, hrecord, hcross⟩ :=
    hu.exists_retainedTransition_floorTransport_crossing_registry hν hr hrs hs hcharge N
  exact ⟨⟨hcharge, B, hB, hBeq, gap, hgap, frontier, hfrontier, hfrontierEq, J, records, hcard, hfirst, hrecord, hcross⟩⟩

/-- Signed physical work from the two below-floor inputs of the same test. -/
noncomputable def PeriodicRetainedTransitionTest.floorLowLowWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M r q : ℝ) : ℝ :=
  ∫ t in r..q, (⟪periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
    test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t))),
    normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re

set_option maxHeartbeats 1800000 in
/-- Split the signed integral of the actual retained test before drawing
    any conclusion about the Fourier bands of the charged packets. -/
theorem SolvesOn.retainedTransitionWork_eq_high_add_floor_terms {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector}
    {L T ν r q M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T) (hM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (test : PeriodicRetainedTransitionTest K N E L) :
    test.runningWork u r q = test.highInputWork hu M r q + test.floorTransportResidualWork M u r q +
      (if test.second then 0 else test.floorLowLowWork hu M r q) := by
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let floorTerm (t : ℝ) := (⟪periodicFloorMixedRegistrySourceTest M test.shells N E test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound test.second test.selector (c t),
    normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re
  let res (t : ℝ) := (test.floorTransportResidual M (c t)).re
  let low (t : ℝ) := (⟪periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound test.selector (c t),
    normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc 0 q) := hu.continuousOn_velocityFourierCoeff hq n
  have hres := ((Complex.continuous_re.comp_continuousOn (continuousOn_floorTransport_terms test M c hc).1).mono
    (Icc_subset_Icc_left hr)).intervalIntegrable_of_Icc (μ := volume) hrq
  have hlow := ((Complex.continuous_re.comp_continuousOn
    ((continuousOn_periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector test.selectorMeasurable test.selectorBound c hc).inner
      (hu.continuousOn_physicalPeriodicSource hq))).mono (Icc_subset_Icc_left hr)).intervalIntegrable_of_Icc (μ := volume) hrq
  have hpart (t : ℝ) (ht : t ∈ Icc r q) : floorTerm t = res t + if test.second then 0 else low t := by
    have h := congrArg Complex.re (hu.retainedTransition_floor_source_pairing test
      ⟨hr.trans ht.1, ht.2.trans_lt hq⟩ hM)
    cases hb : test.second <;> simpa only [floorTerm, c, res, low, hb, Bool.false_eq_true, if_false, if_true,
      Complex.add_re, Complex.zero_re] using h
  have hint : (∫ t in r..q, floorTerm t) = test.floorTransportResidualWork M u r q +
      (if test.second then 0 else test.floorLowLowWork hu M r q) := by
    have h : (∫ t in r..q, floorTerm t) = ∫ t in r..q, res t + (if test.second then 0 else low t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hpart t (by simpa only [uIcc_of_le hrq] using ht)
    cases hb : test.second
    · simp only [hb, Bool.false_eq_true, if_false] at h ⊢
      exact h.trans (intervalIntegral.integral_add hres hlow)
    · simp only [hb, if_true, add_zero] at h ⊢
      exact h
  calc
    _ = test.highInputWork hu M r q + ∫ t in r..q, floorTerm t :=
      hu.mixedRegistryIntegral_eq_high_add_floor hr hrq hq K M hM test.shells N test.shellsBelow E
        test.zeroNotMem test.sectionCovered test.shellsCovered test.mask test.maskMeasurable test.maskBound
        test.maskSupported test.second test.selector test.selectorMeasurable test.selectorBound
    _ = _ := by rw [hint, add_assoc]

set_option maxHeartbeats 1400000 in
/-- With the low velocity in the differentiated slot, the entire floor
    contribution is controlled by the two localized velocity slots. -/
theorem SolvesOn.exists_floorLowSecondWork_le_energyCap
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) :
    ∃ C ≥ (0 : ℝ), ∀ {r q M cap : ℝ}, 0 ≤ r → r ≤ q → q < T → 0 ≤ M →
      ∀ {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
        (test : PeriodicRetainedTransitionTest K N E L),
      test.second = true → (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      let D := retainedRegistryInputModes N E
      let d (t : ℝ) (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
      let f (t : ℝ) := periodicSolenoidalSectionSignal E test.zeroNotMem (d t)
      let Q := periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
      (∀ t ∈ Icc r q, (∑ i : Fin 3, (⟪Q (f t i), (f t i : PeriodicSignalL2)⟫_ℂ).re) ≤ cap) →
        |test.floorTransportResidualWork M u r q| ≤
          C * (M ^ 2 * Real.sqrt M) * Real.sqrt (cellEnergy 0 u₀) * cap * (q - r) := by
  obtain ⟨C, hC, htest⟩ := exists_floorMixedRegistry_low_second_bound
  refine ⟨C, hC, ?_⟩
  intro r q M cap hr hrq hq hM K N E L test hsecond hKM D d f Q hcap
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let work (t : ℝ) := test.floorTransportResidual M (c t)
  let coeff := C * (M ^ 2 * Real.sqrt M) * Real.sqrt (cellEnergy 0 u₀)
  have hcoeff : 0 ≤ coeff := by dsimp only [coeff]; positivity
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
  have hwork : ContinuousOn work (Icc r q) := (continuousOn_floorTransport_terms test M c hc).1
  have hpoint (t : ℝ) (ht : t ∈ Icc r q) : ‖work t‖ ≤ coeff * cap := by
    have hregular : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hq⟩
    have hpair := hu.retainedTransition_floor_source_pairing test hregular hKM
    dsimp only at hpair
    simp only [hsecond, if_true, add_zero] at hpair
    have hbound := htest hu hν hregular K M hM hKM test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.maskSupported test.selector test.selectorMeasurable test.selectorBound
    dsimp only at hbound
    rw [hpair] at hbound
    have henergy := sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.maskNonneg (d t)
    exact hbound.trans (mul_le_mul_of_nonneg_left (henergy.trans (hcap t ht)) hcoeff)
  change |∫ t in r..q, (work t).re| ≤ _
  calc
    _ ≤ ∫ t in r..q, |(work t).re| := intervalIntegral.abs_integral_le_integral_abs hrq
    _ ≤ ∫ _t in r..q, coeff * cap := intervalIntegral.integral_mono_on hrq
      ((Complex.continuous_re.comp_continuousOn hwork).abs.intervalIntegrable_of_Icc hrq) intervalIntegrable_const
      (fun t ht => (Complex.abs_re_le_norm _).trans (hpoint t ht))
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [coeff]; ring

set_option maxHeartbeats 2600000 in
/-- The exact differentiated-low part of the signed registry is paid from
    the mask energy until an intermediate annulus reaches its energy
    frontier. At such a hit the original prefix has an annular payment. -/
theorem SolvesOn.exists_floorLowSecondWork_le_maskEnergy_or_annular_paid
    {T ν reset δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hreset : reset ∈ Ico 0 T) (hδ : 0 < δ) (base : Space) :
    ∃ C ≥ (0 : ℝ), ∃ P₀ ≥ (1 : ℝ), ∀ {q M P cap : ℝ}, reset ≤ q → q < T → 0 ≤ M → P₀ ≤ P →
      (∃ j : ℤ, ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
        P ≤ periodicDyadicScale j ∧ periodicDyadicScale j < M ∧ reset < w.left ∧ w.right ≤ q ∧
        w.scale = periodicDyadicScale j ∧
        δ ^ 2 = w.scale * ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, w.right)) k) ∨
      ∀ {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
        (test : PeriodicRetainedTransitionTest K N E L),
      test.second = true → (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      let D := retainedRegistryInputModes N E
      let d (t : ℝ) (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
      let f (t : ℝ) := periodicSolenoidalSectionSignal E test.zeroNotMem (d t)
      let Q := periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
      (∀ t ∈ Icc reset q, (∑ i : Fin 3, (⟪Q (f t i), (f t i : PeriodicSignalL2)⟫_ℂ).re) ≤ cap) →
      |test.floorTransportResidualWork M u reset q| ≤
        C * (2 * (P ^ 2 * Real.sqrt P) * Real.sqrt (cellEnergy 0 u₀) + 2 * M ^ 2 * δ) * cap * (q - reset) := by
  obtain ⟨C, hC, hTest⟩ := exists_floorMixedRegistry_low_second_le_annular_frontier
  obtain ⟨P₀, hP₀, hFront⟩ := hu.exists_intermediate_dyadic_energyCap_or_paid_interval hν hmean hreset hδ base
  refine ⟨C, hC, P₀, hP₀, ?_⟩
  intro q M P cap hrq hq hM hP
  rcases hFront (M := M) hP hrq hq with hAnnular | hPay
  · right
    intro K N E L test hsecond hKM D d f Q hcap
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let work (t : ℝ) := test.floorTransportResidual M (c t)
    let coeff := C * (2 * (P ^ 2 * Real.sqrt P) * Real.sqrt (cellEnergy 0 u₀) + 2 * M ^ 2 * δ)
    have hcoeff : 0 ≤ coeff := by dsimp only [coeff]; positivity
    have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc reset q) :=
      (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hreset.1)
    have hwork : ContinuousOn work (Icc reset q) := (continuousOn_floorTransport_terms test M c hc).1
    have hPoint (t : ℝ) (ht : t ∈ Icc reset q) : ‖work t‖ ≤ coeff * cap := by
      have hregular : t ∈ Ico 0 T := ⟨hreset.1.trans ht.1, ht.2.trans_lt hq⟩
      have hpair := hu.retainedTransition_floor_source_pairing test hregular hKM
      dsimp only at hpair
      simp only [hsecond, if_true, add_zero] at hpair
      have hAt (b : ℕ) (hLo : P ≤ (2 : ℝ) ^ b) (hHi : (2 : ℝ) ^ b < M) :
          (2 : ℝ) ^ b * ∑ n ∈ periodicDyadicBandModes (b : ℤ), velocityModeEnergy (fun x => u (x, t)) n ≤ δ ^ 2 := by
        have hLo' : P ≤ periodicDyadicScale (b : ℤ) := by simpa only [periodicDyadicScale, zpow_natCast] using hLo
        have hHi' : periodicDyadicScale (b : ℤ) < M := by simpa only [periodicDyadicScale, zpow_natCast] using hHi
        simpa only [periodicDyadicScale, zpow_natCast] using hAnnular t ht (b : ℤ) hLo' hHi'
      have hbound := hTest hu hν.le hregular (zero_le_one.trans (hP₀.trans hP)) hM hδ.le
        hAt
        K hKM test.shells N E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
        test.maskNonneg test.maskSupported test.selector test.selectorMeasurable test.selectorBound
      dsimp only at hbound
      rw [hpair] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_left (hcap t ht) hcoeff)
    change |∫ t in reset..q, (work t).re| ≤ _
    calc
      _ ≤ ∫ t in reset..q, |(work t).re| := intervalIntegral.abs_integral_le_integral_abs hrq
      _ ≤ ∫ _t in reset..q, coeff * cap := intervalIntegral.integral_mono_on hrq
        ((Complex.continuous_re.comp_continuousOn hwork).abs.intervalIntegrable_of_Icc hrq) intervalIntegrable_const
        (fun t ht => (Complex.abs_re_le_norm _).trans (hPoint t ht))
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [coeff]; ring
  · exact Or.inl hPay

/-- Signed affine or exterior work of the original two-low receiver. -/
noncomputable def PeriodicRetainedTransitionTest.floorChartWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (part : FloorChartContribution) (M : ℝ) (u : Velocity)
    (center : ℝ → Space) (χ : ℝ × Space → ℝ) (r q : ℝ) : ℝ :=
  let f (t : ℝ) (x : Space) := u (x, t)
  let U (t : ℝ) := periodicLowFrequencyVelocity M (f t)
  let Ψ (t : ℝ) := periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector (velocityFourierCoeff (f t))
  match part with
  | .affine => ∫ t in r..q, cellIntegral 0
      (fun x => χ (t, x) * dotVelocity (Ψ t x) (fderiv ℝ (U t) (center t) (x - center t)))
  | .exterior => ∫ t in r..q, cellIntegral 0
      (fun x => (1 - χ (t, x)) * dotVelocity (Ψ t x) (U t x - U t (center t)))

/-- Absolute affine and exterior contributions of the same two-low test. -/
noncomputable def PeriodicRetainedTransitionTest.floorTaylorDebits
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (M : ℝ) (u : Velocity)
    (center : ℝ → Space) (χ : ℝ × Space → ℝ) (r q : ℝ) : ℝ :=
  |test.floorChartWork .affine M u center χ r q| + |test.floorChartWork .exterior M u center χ r q|

/-- The source test is the same signed chart work on every regular prefix. -/
theorem PeriodicRetainedTransitionTest.floorChartWork_eq_sourceIntegral
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r q M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (part : FloorChartContribution) (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T)
    (center : ℝ → Space) (χ : ℝ × Space → ℝ) (hχ : ContinuousOn χ (Icc r q ×ˢ univ)) :
    let G (t : ℝ) := periodicFloorChartSourceTest part M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t)))
      (center t) (fun x => χ (t, x))
    test.floorChartWork part M u center χ r q = ∫ t in r..q, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re := by
  intro G
  let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, t))
  let Ψ (t : ℝ) := periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t)))
  have hwork : test.floorChartWork part M u center χ r q =
      ∫ t in r..q, cellIntegral 0 (fun x => dotVelocity (Ψ t x) (part.field (U t) (center t) (fun y => χ (t, y)) x)) := by
    cases part <;> unfold floorChartWork <;> apply congrArg (fun f : ℝ → ℝ => ∫ t in r..q, f t)
    all_goals
      funext t
      apply congrArg (cellIntegral 0)
      funext x
      simp only [FloorChartContribution.field, dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [hwork]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hrq] at ht
  have hcut : Continuous (fun x => χ (t, x)) :=
    continuousOn_univ.mp (hχ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht, mem_univ _⟩))
  exact (hu.floorChartSourceTest_pairing_eq_work ⟨hr.trans ht.1, ht.2.trans_lt hq⟩ part M test.shells N E
    test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.selector (center t) (fun x => χ (t, x)) hcut).symm

/-- The marked contribution of the original two-low Fourier source. -/
noncomputable def PeriodicRetainedTransitionTest.floorLowLowMarkedWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M : ℝ) (J : Finset OwnershipSpatialSourceIndex)
    (marked : Finset OwnershipInputPacketIndex) (r q : ℝ) : ℝ :=
  ownershipMarkedPacketWork r q (ownershipMarkedInputPairs J marked)
    (fun t => periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t))))
    (normalizedFourierSourceAt hu zero_lt_one 0)

/-- The same marked two-low work after localizing both inputs in the
    enlarged hull. The receiver is still the original retained test. -/
noncomputable def PeriodicRetainedTransitionTest.floorLowLowLocalizedMarkedWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M : ℝ) (J : Finset OwnershipSpatialSourceIndex)
    (marked : Finset OwnershipInputPacketIndex) (b : PeriodicFramePhase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (r q : ℝ) : ℝ :=
  ownershipMarkedPacketWork r q (ownershipMarkedInputPairs J marked)
    (fun t => periodicFloorLowLowLocalizedSourceTest M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound b hb hb₁ test.selector (velocityFourierCoeff (fun x => u (x, t))))
    (normalizedFourierSourceAt hu zero_lt_one 0)

/-- The energy in the retained frequencies supplying the floor receiver. -/
noncomputable def PeriodicRetainedTransitionTest.floorReceiverEnergy
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (_test : PeriodicRetainedTransitionTest K N E L) (M : ℝ) (u : Velocity) (t : ℝ) : ℝ :=
  let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 64 * M)
  ∑ n ∈ D, velocityModeEnergy (fun x => u (x, t)) n

/-- The marked two-low work evaluated with the localized output strip
    and Fourier data restricted to the receiver band. -/
noncomputable def PeriodicRetainedTransitionTest.floorLowLowBandMarkedWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M : ℝ) (J : Finset OwnershipSpatialSourceIndex)
    (marked : Finset OwnershipInputPacketIndex) (r q : ℝ) : ℝ :=
  ownershipMarkedPacketWork r q (ownershipMarkedInputPairs J marked)
    (fun t => periodicFloorLowLowBandSourceTest M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector (fun n =>
        if M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 64 * M then
          velocityFourierCoeff (fun x => u (x, t)) n else 0))
    (normalizedFourierSourceAt hu zero_lt_one 0)

/-- The near-floor restriction holds before packet analysis and therefore
    survives the exact marked projection. -/
theorem PeriodicRetainedTransitionTest.floorLowLowMarkedWork_eq_band
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r q M : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex) :
    test.floorLowLowMarkedWork hu M J marked r q = test.floorLowLowBandMarkedWork hu M J marked r q := by
  unfold floorLowLowMarkedWork floorLowLowBandMarkedWork
  congr 1
  exact funext fun t =>
    (periodicFloorLowLowSourceTest_eq_bandSourceTest M K hKM test.shells N E test.zeroNotMem
      test.mask test.maskMeasurable test.maskBound test.maskSupported test.selector test.selectorBound
      (velocityFourierCoeff (fun x => u (x, t)))).trans
      (periodicFloorLowLowBandSourceTest_eq_cutReceiver M K hKM test.shells N E test.zeroNotMem
        test.mask test.maskMeasurable test.maskBound test.maskSupported test.selector (velocityFourierCoeff (fun x => u (x, t))))

/-- Signed affine or exterior work accounted for by pairs with two marked inputs. -/
noncomputable def PeriodicRetainedTransitionTest.floorChartMarkedWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (part : FloorChartContribution) (M : ℝ)
    (center : ℝ → Space) (χ : ℝ × Space → ℝ) (J : Finset OwnershipSpatialSourceIndex)
    (marked : Finset OwnershipInputPacketIndex) (r q : ℝ) : ℝ :=
  ownershipMarkedPacketWork r q (ownershipMarkedInputPairs J marked)
    (fun t => periodicFloorChartSourceTest part M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t)))
      (center t) (fun x => χ (t, x))) (normalizedFourierSourceAt hu zero_lt_one 0)

/-- The signed chart work still exposed to the queue. -/
noncomputable def PeriodicRetainedTransitionTest.floorChartUnmarkedWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (part : FloorChartContribution) (M : ℝ)
    (center : ℝ → Space) (χ : ℝ × Space → ℝ) (J : Finset OwnershipSpatialSourceIndex)
    (marked : Finset OwnershipInputPacketIndex) (r q : ℝ) : ℝ :=
  test.floorChartWork part M u center χ r q - test.floorChartMarkedWork hu part M center χ J marked r q

@[simp] theorem PeriodicRetainedTransitionTest.floorChartUnmarkedWork_empty
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r q M : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (part : FloorChartContribution)
    (center : ℝ → Space) (χ : ℝ × Space → ℝ) (J : Finset OwnershipSpatialSourceIndex) :
    test.floorChartUnmarkedWork hu part M center χ J ∅ r q = test.floorChartWork part M u center χ r q := by
  simp [floorChartUnmarkedWork, floorChartMarkedWork, ownershipMarkedPacketWork, ownershipMarkedInputPairs]

@[simp] theorem PeriodicRetainedTransitionTest.floorChartUnmarkedWork_reset
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r M : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (part : FloorChartContribution)
    (center : ℝ → Space) (χ : ℝ × Space → ℝ) (J : Finset OwnershipSpatialSourceIndex)
    (marked : Finset OwnershipInputPacketIndex) :
    test.floorChartUnmarkedWork hu part M center χ J marked r r = 0 := by
  cases part <;> simp [floorChartUnmarkedWork, floorChartWork, floorChartMarkedWork, ownershipMarkedPacketWork]

/-- First-hit records for affine and exterior work on a regular floor block. -/
structure RetainedFloorChartRegistry {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (r s M radius τ : ℝ) (N : ℕ) where
  frontier : ℝ
  frontier_pos : 0 < frontier
  packets : Finset OwnershipSpatialSourceIndex
  records : Finset (Finset OwnershipInputPacketIndex × ℝ)
  records_card : records.card ≤ 2 ^ (ownershipRegistryInputLabels packets).card
  records_first : ∀ e ∈ records, e.1 ⊆ ownershipRegistryInputLabels packets ∧ e.2 ∈ Ioc r s ∧
    hu.ownershipInputClusterPower e.1 e.2 = frontier ∧ ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < frontier
  first_crossing_unmarked : ∀ {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (part : FloorChartContribution)
    (center : ℝ → Space), ContinuousOn center (Icc r s) →
    ∀ (χ : ℝ × Space → ℝ), ContinuousOn χ (Icc r s ×ˢ univ) →
    (∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, |χ (t, x)| ≤ 1) →
    (∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, χ (t, x) ≠ 0 → ‖x - center t‖ ≤ radius) →
    ∀ (marked : Finset OwnershipInputPacketIndex) {stop : ℝ}, stop ∈ Ioc r s →
    let work := test.floorChartUnmarkedWork hu part M center χ packets marked r
    τ < |work stop| →
    ∃ q ∈ Ioo r stop, |work q| = τ ∧ (∀ t ∈ Ico r q, |work t| < τ) ∧
      ∃ P ⊆ ownershipRegistryInputLabels packets, P.Nonempty ∧
        (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty) ∧
        (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records)

/-- The original chart crossing is the registry test with an empty marked list. -/
theorem RetainedFloorChartRegistry.first_crossing
    {T ν r s M radius τ : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorChartRegistry hu r s M radius τ N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (part : FloorChartContribution)
    (center : ℝ → Space) (hc : ContinuousOn center (Icc r s))
    (χ : ℝ × Space → ℝ) (hχ : ContinuousOn χ (Icc r s ×ˢ univ))
    (hb : ∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, |χ (t, x)| ≤ 1)
    (hcore : ∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, χ (t, x) ≠ 0 → ‖x - center t‖ ≤ radius)
    {stop : ℝ} (hstop : stop ∈ Ioc r s) :
    let work := test.floorChartWork part M u center χ r
    τ < |work stop| →
    ∃ q ∈ Ioo r stop, |work q| = τ ∧ (∀ t ∈ Ico r q, |work t| < τ) ∧
      ∃ P ⊆ ownershipRegistryInputLabels registry.packets, P.Nonempty ∧
        (∀ j ∈ P, (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty) ∧
        (registry.frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ registry.records) := by
  simpa only [PeriodicRetainedTransitionTest.floorChartUnmarkedWork_empty, Finset.notMem_empty, not_false_eq_true, true_and] using
    registry.first_crossing_unmarked test part center hc χ hχ hb hcore ∅ hstop

set_option maxHeartbeats 1500000 in
/-- Fix one registry for both chart contributions before choosing the
    retained test. Excess work gives a first hit and a strictly earlier
    input record, or an input cluster already at the frontier at reset. -/
theorem SolvesOn.exists_retainedFloorChartRegistry {T ν r s M radius τ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hM : 0 ≤ M) (hR : 0 ≤ radius)
    (hτ : 0 < τ) (N : ℕ) : Nonempty (RetainedFloorChartRegistry hu r s M radius τ N) := by
  obtain ⟨B, hB, hbound⟩ := hu.exists_uniform_floorChartSourceTest_bound hν hM hR N
  let modes := annularCutoffModes M
  obtain ⟨J, hpacket⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry_of_unmarked_charge hs hτ hB modes
  obtain ⟨frontier, hfrontier, records, hcard, hrec, hfind⟩ :=
    hu.exists_unmarked_registry_input_crossing_records hr hrs hs hτ hB J
  refine ⟨⟨frontier, hfrontier, J, records, hcard, hrec, ?_⟩⟩
  intro K E L test part center hc χ hχ hχ₁ hcore marked stop hstop work hexcess
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let G (t : ℝ) := periodicFloorChartSourceTest part M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector (c t) (center t) (fun x => χ (t, x))
  let G' (t : ℝ) := G (max r t)
  let pairs := ownershipMarkedInputPairs J marked
  have hG : ContinuousOn G (Icc r s) :=
    continuousOn_periodicFloorChartSourceTest part M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector test.selectorMeasurable test.selectorBound c
      (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)) center hc χ hχ
  have hG' : ContinuousOn G' (Icc 0 s) :=
    hG.comp (continuous_const.max continuous_id).continuousOn (fun t ht => ⟨le_max_left _ _, max_le hrs.le ht.2⟩)
  have hF : ContinuousOn F (Icc r s) := (hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr)
  have heq (q : ℝ) (hq : q ∈ Icc r s) :
      test.floorChartWork part M u center χ r q = ∫ t in r..q, (⟪G t, F t⟫_ℂ).re :=
    test.floorChartWork_eq_sourceIntegral hu part hr hq.1 (hq.2.trans_lt hs) center χ
      (hχ.mono fun _ hz => ⟨⟨hz.1.1, hz.1.2.trans hq.2⟩, hz.2⟩)
  have hcont : ContinuousOn work (Icc r s) := by
    have hmain := (Complex.continuous_re.comp_continuousOn (hG.inner hF)).intervalIntegrable_of_Icc (μ := volume) hrs.le
    have hcoeff (z : OwnershipSpatialSourceIndex) :
        ContinuousOn (fun t => ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ)
          (Icc r s) := by
      let A := innerSL ℂ (physicalSourcePacketAtom z)
      simpa only [physicalSourcePacketAnalysis_apply] using
        ((A.continuous.comp_continuousOn hG).inner (A.continuous.comp_continuousOn hF))
    have hsum := Complex.continuous_re.comp_continuousOn (continuousOn_finset_sum pairs fun z _ => hcoeff z)
    have hmarked := hsum.intervalIntegrable_of_Icc (μ := volume) hrs.le
    have hcont := (intervalIntegral.continuousOn_primitive_interval' hmain (left_mem_uIcc : r ∈ uIcc r s)).sub
      (intervalIntegral.continuousOn_primitive_interval' hmarked (left_mem_uIcc : r ∈ uIcc r s))
    rw [uIcc_of_le hrs.le] at hcont
    exact hcont.congr (fun q hq => congrArg (fun x => x - ownershipMarkedPacketWork r q pairs G F) (heq q hq))
  have hreset : |work r| < τ := by simpa only [work, PeriodicRetainedTransitionTest.floorChartUnmarkedWork_reset, abs_zero] using hτ
  obtain ⟨q, hq, hhit, hfirst⟩ := exists_first_crossing hstop.1.le
    (hcont.mono (Icc_subset_Icc_right hstop.2)).abs hreset hexcess.le
  have hqstop : q < stop := lt_of_le_of_ne hq.2 fun he => hexcess.ne (he ▸ hhit.symm)
  have hqs : q ∈ Ioc r s := ⟨hq.1, hq.2.trans hstop.2⟩
  have hnorm (t : ℝ) (ht : t ∈ Ioc r q) : ‖G' t‖ ≤ B := by
    have ht' : t ∈ Icc r s := ⟨ht.1.le, ht.2.trans hqs.2⟩
    have hcut : Continuous (fun x => χ (t, x)) :=
      continuousOn_univ.mp (hχ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht', mem_univ _⟩))
    rw [show G' t = G t from congrArg G (max_eq_right ht.1.le)]
    exact hbound t ⟨hr.trans ht'.1, ht'.2.trans_lt hs⟩ K test.shells E test.zeroNotMem test.sectionCovered
      (fun k hk => (test.shellsBelow k hk).le) test.mask test.maskMeasurable test.maskBound test.maskSupported
      test.selector test.selectorBound (center t) (fun x => χ (t, x)) hcut (hχ₁ t ht') (hcore t ht') part
  have hsupport (t : ℝ) (_ : t ∈ Ioc r q) (z : PeriodicSourceIndex) (hz : z ∉ sourceInputPairs modes) :
      physicalPeriodicSourceBasis.repr (G' t) z = 0 :=
    periodicFloorChartSourceTest_repr_eq_zero_of_notMem part M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector (c (max r t)) (center (max r t)) (fun x => χ (max r t, x)) z hz
  have hrunEq : work q = (∫ t in r..q, (⟪G' t, F t⟫_ℂ).re) - ownershipMarkedPacketWork r q pairs G' F := by
    apply congrArg₂ Sub.sub
    · change test.floorChartWork part M u center χ r q = _
      rw [heq q ⟨hq.1.le, hqs.2⟩]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hq.1.le] at ht
      exact congrArg (fun H : PhysicalPeriodicSource => (⟪H, F t⟫_ℂ).re) (congrArg G (max_eq_right ht.1)).symm
    · change ownershipMarkedPacketWork r q pairs G F = _
      unfold ownershipMarkedPacketWork
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hq.1.le] at ht
      exact congrArg (fun H : PhysicalPeriodicSource =>
        (∑ z ∈ pairs, ⟪physicalSourcePacketAnalysis H z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re)
        (congrArg G (max_eq_right ht.1)).symm
  have hcharge : τ ≤ |(∫ t in r..q, (⟪G' t, F t⟫_ℂ).re) - ownershipMarkedPacketWork r q pairs G' F| := by
    rw [← hrunEq, hhit]
  obtain ⟨Q, hQ, hmass⟩ := hpacket modes (fun _ h => h) pairs G' hG' hr hqs le_rfl hnorm hsupport hcharge
  exact ⟨q, ⟨hq.1, hqstop⟩, hhit, hfirst, hfind modes marked hqs le_rfl Q hQ hmass⟩

/-- Signed Taylor work already accounted for by pairs of marked inputs. -/
noncomputable def PeriodicRetainedTransitionTest.floorTaylorMarkedWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M : ℝ) (center : ℝ → Space) (χ : ℝ × Space → ℝ)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex) (r q : ℝ) : ℝ :=
  ownershipMarkedPacketWork r q (ownershipMarkedInputPairs J marked)
    (fun t => periodicFloorTaylorSourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t))) (center t) (fun x => χ (t, x)))
    (normalizedFourierSourceAt hu zero_lt_one 0)

set_option maxHeartbeats 2000000 in
/-- A charged two-low endpoint gives an earlier unmarked Taylor input record
    when the affine, exterior, and previously marked work fit their allocation. -/
theorem SolvesOn.exists_retainedTransition_floorTaylor_unmarked_registry
    {T ν r s M radius minimumCharge : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hmin : 0 < minimumCharge) (hM : 1 ≤ M) (N : ℕ) :
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ labels.card ∧
      (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
        ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
      ∀ {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
        (center : ℝ → Space), ContinuousOn center (Icc r s) →
        ∀ (χ : ℝ × Space → ℝ), ContinuousOn χ (Icc r s ×ˢ univ) →
        (∃ C : Set Space, IsCompact C ∧ ∀ t ∈ Icc r s, ∀ x ∉ C, χ (t, x) = 0) →
        (∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, |χ (t, x)| ≤ 1) →
        (∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, χ (t, x) ≠ 0 → ‖x - center t‖ ≤ radius) →
        ∀ (marked : Finset OwnershipInputPacketIndex) {stop τ : ℝ}, stop ∈ Ioc r s → minimumCharge ≤ τ →
        τ + test.floorTaylorDebits M u center χ r stop + |test.floorTaylorMarkedWork hu M center χ J marked r stop| <
          |test.floorLowLowWork hu M r stop| →
        let run (q : ℝ) := periodicFloorTaylorRunningWork M test.shells N E test.zeroNotMem test.mask
          test.maskMeasurable test.maskBound test.selector u center χ r q - test.floorTaylorMarkedWork hu M center χ J marked r q
        ∃ q ∈ Ioo r stop, |run q| = τ ∧ (∀ t ∈ Ico r q, |run t| < τ) ∧
          ∃ P ⊆ labels, P.Nonempty ∧ (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  obtain ⟨frontier, hfrontier, J, records, hcard, hrec, hregistry⟩ :=
    hu.exists_floorTaylor_unmarked_input_crossing_registry (R := radius) hν hr hrs hs hmin (zero_le_one.trans hM) N
  refine ⟨frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro K E L test center hc χ hχ hcompact hbound hradius marked stop τ hstop hτ hcharge run
  obtain ⟨_, hsplit⟩ := hu.floorLowLow_running_eq_affine_add_taylor_add_exterior hν hr hrs.le hs M hM
    test.shells N E test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.selector
    test.selectorMeasurable test.selectorBound center hc χ hχ
  let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, t))
  let Ψ (t : ℝ) := periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t)))
  let affine := ∫ t in r..stop, cellIntegral 0
    (fun x => χ (t, x) * dotVelocity (Ψ t x) (fderiv ℝ (U t) (center t) (x - center t)))
  let exterior := ∫ t in r..stop, cellIntegral 0
    (fun x => (1 - χ (t, x)) * dotVelocity (Ψ t x) (U t x - U t (center t)))
  let spent := test.floorTaylorMarkedWork hu M center χ J marked r stop
  have hsum : test.floorLowLowWork hu M r stop = (affine + exterior) + (spent + run stop) := by
    calc
      _ = affine + periodicFloorTaylorRunningWork M test.shells N E test.zeroNotMem test.mask
          test.maskMeasurable test.maskBound test.selector u center χ r stop + exterior := hsplit stop ⟨hstop.1.le, hstop.2⟩
      _ = _ := by dsimp only [run, spent]; ring
  have hdebits : |test.floorLowLowWork hu M r stop| ≤ test.floorTaylorDebits M u center χ r stop +
      |test.floorTaylorMarkedWork hu M center χ J marked r stop| + |run stop| := by
    rw [hsum]
    change |(affine + exterior) + (spent + run stop)| ≤ (|affine| + |exterior|) + |spent| + |run stop|
    linarith only [abs_add_le (affine + exterior) (spent + run stop), abs_add_le affine exterior, abs_add_le spent (run stop)]
  exact hregistry K test.shells E test.zeroNotMem test.sectionCovered (fun k hk => (test.shellsBelow k hk).le)
    test.mask test.maskMeasurable test.maskBound test.maskSupported test.selector test.selectorMeasurable test.selectorBound
    center hc χ hχ hcompact hbound hradius marked hstop hτ (show τ < |run stop| by linarith only [hcharge, hdebits])

set_option maxHeartbeats 1800000 in
/-- If the other contributions fit their tolerances, excess in the
    retained mixed work selects a first crossing of its actual Taylor term. -/
theorem SolvesOn.exists_retainedTransition_floorTaylor_first_crossing {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector}
    {L T ν r q M τ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrq : r < q) (hq : q < T)
    (hM : 1 ≤ M) (hfloor : ∀ k ∈ K, M ≤ periodicDyadicScale k) (hτ : 0 < τ)
    (test : PeriodicRetainedTransitionTest K N E L)
    (center : ℝ → Space) (hc : ContinuousOn center (Icc r q))
    (χ : ℝ × Space → ℝ) (hχ : ContinuousOn χ (Icc r q ×ˢ univ)) :
    let run := periodicFloorTaylorRunningWork M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector u center χ r
    τ + |test.highInputWork hu M r q| + |test.floorTransportResidualWork M u r q| + test.floorTaylorDebits M u center χ r q <
      test.runningWork u r q →
    test.second = false ∧ ∃ t ∈ Ioo r q, |run t| = τ ∧ ∀ s ∈ Ico r t, |run s| < τ := by
  intro run hexcess
  let f (t : ℝ) (x : Space) := u (x, t)
  let U (t : ℝ) := periodicLowFrequencyVelocity M (f t)
  let Ψ (t : ℝ) := periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector (velocityFourierCoeff (f t))
  let affine := ∫ t in r..q, cellIntegral 0
    (fun x => χ (t, x) * dotVelocity (Ψ t x) (fderiv ℝ (U t) (center t) (x - center t)))
  let outside := ∫ t in r..q, cellIntegral 0
    (fun x => (1 - χ (t, x)) * dotVelocity (Ψ t x) (U t x - U t (center t)))
  change τ + |test.highInputWork hu M r q| + |test.floorTransportResidualWork M u r q| + (|affine| + |outside|) <
    test.runningWork u r q at hexcess
  have hsplit := hu.retainedTransitionWork_eq_high_add_floor_terms hr hrq.le hq hfloor test
  have hhigh := le_abs_self (test.highInputWork hu M r q)
  have hres := le_abs_self (test.floorTransportResidualWork M u r q)
  have habs := abs_nonneg affine
  have hout := abs_nonneg outside
  have hsecond : test.second = false := by
    cases hb : test.second with
    | false => rfl
    | true =>
      simp only [hb, if_true, add_zero] at hsplit
      exfalso
      linarith only [hsplit, hexcess, hhigh, hres, habs, hout, hτ]
  have hcharge : τ + |affine| + |outside| < |test.floorLowLowWork hu M r q| := by
    simp only [hsecond, Bool.false_eq_true, if_false] at hsplit
    linarith only [hsplit, hexcess, hhigh, hres, le_abs_self (test.floorLowLowWork hu M r q)]
  exact ⟨hsecond, hu.exists_floorLowLow_taylor_first_crossing hν hr hrq.le hq hτ M hM
    test.shells N E test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.selector
    test.selectorMeasurable test.selectorBound center hc χ hχ hcharge⟩

set_option maxHeartbeats 2300000 in
/-- Choose the packet list and its records before the retained test and
    chart. Work that exceeds the other contributions yields a charged
    Taylor bundle and its earlier input record in this fixed list. -/
theorem SolvesOn.exists_retainedTransition_floorTaylor_input_registry
    {T ν r s floor radius minimumCharge : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r)
    (hrs : r < s) (hs : s < T) (hminimum : 0 < minimumCharge) (hfloor : 1 ≤ floor) (N : ℕ) :
    ∃ B > (0 : ℝ), ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      let modes := annularCutoffModes floor
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ labels.card ∧
      (∀ e ∈ records, e.1 ⊆ labels ∧ e.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower e.1 e.2 = frontier ∧
        ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < frontier) ∧
      ∀ {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L),
      (∀ k ∈ K, floor ≤ periodicDyadicScale k) →
      ∀ (center : ℝ → Space), ContinuousOn center (Icc r s) →
      ∀ (χ : ℝ × Space → ℝ), ContinuousOn χ (Icc r s ×ˢ univ) →
      (∃ C : Set Space, IsCompact C ∧ ∀ t ∈ Icc r s, ∀ x ∉ C, χ (t, x) = 0) →
      (∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, |χ (t, x)| ≤ 1) →
      (∀ t ∈ Icc r s, ∀ x ∈ periodicCell 0, χ (t, x) ≠ 0 → ‖x - center t‖ ≤ radius) →
      ∀ {q τ : ℝ}, q ∈ Ioc r s → minimumCharge ≤ τ →
      τ + |test.highInputWork hu floor r q| + |test.floorTransportResidualWork floor u r q| +
        test.floorTaylorDebits floor u center χ r q < test.runningWork u r q →
      let run := periodicFloorTaylorRunningWork floor test.shells N E test.zeroNotMem test.mask test.maskMeasurable
        test.maskBound test.selector u center χ r
      test.second = false ∧ ∃ t ∈ Ioo r q, |run t| = τ ∧ (∀ v ∈ Ico r t, |run v| < τ) ∧
      ∃ Q : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ Q, z.2 ∈ J ∧ (ownershipInputPacketModes z.2.1 ∩ modes).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ modes).Nonempty) ∧
        (τ / (2 * B * Real.sqrt (t - r))) ^ 2 ≤
          (∑ z ∈ Q, ‖∫ v in Ioc r t, ⟪ownershipInteractionPacketAtom (r := r) (s := t) z v,
            normalizedFourierSourceAt hu zero_lt_one 0 v⟫_ℂ‖ ^ 2) ∧
      ∃ P ⊆ labels, P.Nonempty ∧ (∀ z ∈ P, (ownershipInputPacketModes z ∩ modes).Nonempty) ∧
        (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ v ∈ Ioo r t, (P, v) ∈ records) := by
  obtain ⟨B, hB, frontier, hfrontier, J, records, hcard, hrec, hregistry⟩ :=
    hu.exists_floorTaylor_input_crossing_registry (R := radius) hν hr hrs hs hminimum
      (zero_le_one.trans hfloor) N
  refine ⟨B, hB, frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro K E L test hKM center hc χ hχ hcomp hχ₁ hcore q τ hq hτ hexcess run
  have hsub : Icc r q ⊆ Icc r s := Icc_subset_Icc_right hq.2
  obtain ⟨hsecond, t, ht, hhit, hfirst⟩ := hu.exists_retainedTransition_floorTaylor_first_crossing hν hr hq.1
    (hq.2.trans_lt hs) hfloor hKM (hminimum.trans_le hτ) test center (hc.mono hsub)
    χ (hχ.mono (fun _ hx => ⟨hsub hx.1, hx.2⟩)) hexcess
  obtain ⟨hdetect, _⟩ := hregistry K test.shells E test.zeroNotMem test.sectionCovered
    (fun k hk => (test.shellsBelow k hk).le) test.mask test.maskMeasurable test.maskBound test.maskSupported
    test.selector test.selectorMeasurable test.selectorBound center hc χ hχ hcomp hχ₁ hcore
  exact ⟨hsecond, t, ht, hhit, hfirst,
    hdetect (q := t) (b := τ) ⟨ht.1, ht.2.le.trans hq.2⟩ hτ hhit.ge⟩

/-- A padded Fourier section covers the complete bands of every retained
    input, including adjacent bands that carry no mask. -/
theorem retainedRegistryInputModes_exists_padded_band_cover {K : Finset ℤ} {E : Finset WaveVector} (N : ℕ)
    (hK : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (hpad : ∀ k : ℕ, k < N + 2 → periodicDyadicBandModes (k : ℤ) ⊆ E) :
    ∃ cover : Finset ℤ, K ⊆ cover ∧ (∀ k ∈ cover, periodicDyadicBandModes k ⊆ E) ∧
      ∀ n ∈ retainedRegistryInputModes N E, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ cover := by
  let cover := K ∪ (Finset.range (N + 2)).image (fun k : ℕ => (k : ℤ))
  refine ⟨cover, Finset.subset_union_left, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · exact hK k hk
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact hpad j (Finset.mem_range.mp hj)
  · intro n hn k hk
    have hk₀ : 0 < k := lt_of_not_ge fun h => by
      rw [periodicDyadicBandModes_eq_empty_of_nonpos h] at hk
      exact Finset.notMem_empty _ hk
    have hdouble : periodicDyadicScale ((N + 2 : ℕ) : ℤ) = 4 * periodicDyadicScale (N : ℤ) := by
      simp only [periodicDyadicScale, zpow_natCast, pow_add]
      ring
    have hklt : k < ((N + 2 : ℕ) : ℤ) := by
      by_contra! h
      have hcap := (Finset.mem_filter.mp hn).2
      exact ((mem_periodicDyadicBandModes.mp hk).1.trans_le hcap).not_ge
        (hdouble.symm.trans_le (periodicDyadicScale_mono h))
    have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk₀.le
    have hlt : k.toNat < N + 2 := by exact_mod_cast (hcast.trans_lt hklt)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr hlt, hcast⟩)

/-- A terminal seed can be padded for the retained input cover before the
    queue runs, with a symmetric section that excludes the zero mode. -/
theorem exists_retainedTransition_padded_section (K : Finset ℤ) (N : ℕ) (seed : Finset WaveVector)
    (hseed : (0 : WaveVector) ∉ seed) :
    ∃ E : Finset WaveVector, seed ⊆ E ∧ (0 : WaveVector) ∉ E ∧ (∀ n, -n ∈ E ↔ n ∈ E) ∧
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) ∧
      ∀ k : ℕ, k < N + 2 → periodicDyadicBandModes (k : ℤ) ⊆ E := by
  classical
  let shells := K ∪ (Finset.range (N + 2)).image (fun k : ℕ => (k : ℤ))
  let modes := seed ∪ shells.biUnion periodicDyadicBandModes
  let E := modes ∪ modes.image Neg.neg
  have hmodes : (0 : WaveVector) ∉ modes := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hseed h
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
      exact periodicDyadicBandModes_zero_notMem k hk
  have hband (k : ℤ) (hk : k ∈ shells) : periodicDyadicBandModes k ⊆ E :=
    fun n hn => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, hn⟩))
  have hneg (n : WaveVector) (hn : n ∈ E) : -n ∈ E := by
    rcases Finset.mem_union.mp hn with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, h, rfl⟩)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      simpa only [neg_neg] using Finset.mem_union_left (modes.image Neg.neg) hk
  refine ⟨E, Finset.subset_union_left.trans Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hmodes h
    · obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
      exact hmodes ((neg_eq_zero.mp he) ▸ hk)
  · exact fun n => ⟨fun hn => by simpa only [neg_neg] using hneg (-n) hn, hneg n⟩
  · exact fun k hk => hband k (Finset.mem_union_left _ hk)
  · exact fun k hk => hband k (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))

/-- Enlarge the Fourier section while preserving the mask, collar and
    signed selector of the retained test. -/
def PeriodicRetainedTransitionTest.pad
    {K : Finset ℤ} {N : ℕ} {E E' : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (hEE' : E ⊆ E') (hE'₀ : (0 : WaveVector) ∉ E') :
    PeriodicRetainedTransitionTest K N E' L where
  shells := test.shells
  shellsBelow := test.shellsBelow
  shellsCovered := fun k hk => (test.shellsCovered k hk).trans hEE'
  sectionCovered := fun k hk => (test.sectionCovered k hk).trans hEE'
  zeroNotMem := hE'₀
  mask := test.mask
  maskMeasurable := test.maskMeasurable
  maskBound := test.maskBound
  maskNonneg := test.maskNonneg
  maskSupported := test.maskSupported
  core := test.core
  exterior := test.exterior
  coreMeasurable := test.coreMeasurable
  exteriorMeasurable := test.exteriorMeasurable
  second := test.second
  selector := test.selector
  selectorMeasurable := test.selectorMeasurable
  selectorBound := test.selectorBound
  selectorSupported := test.selectorSupported

/-- Padding the section preserves the work that charged the queue. -/
theorem PeriodicRetainedTransitionTest.runningWork_pad
    {K : Finset ℤ} {N : ℕ} {E E' : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (hEE' : E ⊆ E') (hE'₀ : (0 : WaveVector) ∉ E')
    (u : Velocity) (r q : ℝ) :
    (test.pad hEE' hE'₀).runningWork u r q = test.runningWork u r q := by
  apply intervalIntegral.integral_congr
  intro t _
  let c := velocityFourierCoeff (fun x => u (x, t))
  exact congrArg Complex.re (periodicDyadicMixedConvectionAnalysisSum_eq_of_section_agreement
    K test.shells E E' hEE' test.zeroNotMem hE'₀ test.sectionCovered test.shellsCovered test.mask
    test.maskMeasurable test.maskBound test.maskSupported c c (fun _ _ => rfl) test.second test.selector).symm

/-- The signed contribution of the low advecting velocity. -/
noncomputable def PeriodicRetainedTransitionTest.floorLowFirstTransportWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (M : ℝ) (u : Velocity) (r q : ℝ) : ℝ :=
  ∫ t in r..q, (test.floorLowFirstTransport M (velocityFourierCoeff (fun x => u (x, t)))).re

set_option maxHeartbeats 1700000 in
/-- The signed low advecting work spends the physical dissipation on the
    prefix, with the localized energy cap in its middle slot. -/
theorem SolvesOn.exists_floorLowFirstTransportWork_le_dissipation
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) :
    ∃ C ≥ (0 : ℝ), ∀ {r q M cap : ℝ}, 0 ≤ r → r ≤ q → q < T → 0 ≤ M → 0 ≤ cap →
      ∀ {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
        (test : PeriodicRetainedTransitionTest K N E L),
      let d (t : ℝ) (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then
        velocityFourierCoeff (fun x => u (x, t)) n else 0
      let f (t : ℝ) := periodicSolenoidalSectionSignal E test.zeroNotMem (d t)
      let Q := periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
      (∀ t ∈ Icc r q, (∑ i : Fin 3, (⟪Q (f t i), (f t i : PeriodicSignalL2)⟫_ℂ).re) ≤ cap) →
        |test.floorLowFirstTransportWork M u r q| ≤
          C * (M * Real.sqrt M) * Real.sqrt (cellEnergy 0 u₀) * Real.sqrt cap *
            Real.sqrt ((q - r) * (16 * (dissipationMeasure T ν 0 u (Ioc r q)).toReal / ν)) := by
  obtain ⟨C, hC, hform⟩ := norm_periodicDyadicConvectionAnalysisSum_low_first
  refine ⟨C, hC, ?_⟩
  intro r q M cap hr hrq hq hM hcap₀ K N E L test d f Q hcap
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let D := retainedRegistryInputModes N E
  let work (t : ℝ) := test.floorLowFirstTransport M (c t)
  let m (t : ℝ) := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound (d t)
  let G (t : ℝ) := Real.sqrt (∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m t n i‖) ^ 2)
  let B := Real.sqrt (cellEnergy 0 u₀)
  let coeff := C * (M * Real.sqrt M) * B * Real.sqrt cap
  have hcoeff : 0 ≤ coeff := by dsimp only [coeff, B]; positivity
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) (Icc r q) := by
    by_cases hn : n ∈ D
    · simpa only [d, c, D, if_pos hn] using hc n
    · simpa only [d, D, if_neg hn] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := Icc r q))
  have hwork : ContinuousOn work (Icc r q) := (continuousOn_floorTransport_terms test M c hc).2
  have hG : ContinuousOn G (Icc r q) := by
    apply Real.continuous_sqrt.comp_continuousOn
    refine continuousOn_finset_sum E fun n _ => continuousOn_finset_sum Finset.univ fun i _ => ?_
    have hm := continuousOn_periodicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d hd n
    exact (continuousOn_const.mul (((continuous_apply i).comp_continuousOn hm).norm)).pow 2
  obtain ⟨hbudget, _⟩ := hu.periodicFloor_integral_output_bounds hν hr hrq hq D E (Finset.filter_subset _ _)
    test.zeroNotMem K test.mask test.maskMeasurable test.maskBound test.maskSupported
  have hpoint (t : ℝ) (ht : t ∈ Icc r q) : ‖work t‖ ≤ coeff * G t := by
    let low (n : WaveVector) := if frequencyMagnitude n ≤ M then d t n else 0
    let g := periodicSolenoidalSectionSignal E test.zeroNotMem low
    let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound (d t)
    let F := D.filter (fun n => frequencyMagnitude n ≤ M)
    have hlo (i : Fin 3) (n : WaveVector) (hn : M < frequencyMagnitude n) :
        UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0 := by
      change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => lerayMode k (low k) i)) n = 0
      simp [mFourierCoeff_periodicModeSynthesis, low, hn.not_ge]
    have hlow : low = (fun n => if n ∈ F then c t n else 0) := by
      funext n
      by_cases hn : frequencyMagnitude n ≤ M <;> simp [low, d, c, F, D, hn]
    have hg (i : Fin 3) : ‖g i‖ ≤ B := by
      dsimp only [g]
      rw [hlow]
      exact hu.norm_cutSolenoidalSection_le_initial hν.le ⟨hr.trans ht.1, ht.2.trans_lt hq⟩ F E test.zeroNotMem
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) i
    have hv (i : Fin 3) : ‖v i‖ ≤ Real.sqrt cap := by
      have hnorm := sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic E test.zeroNotMem test.mask test.maskMeasurable
        test.maskBound test.maskNonneg (d t)
      rw [← Real.sqrt_sq (norm_nonneg (v i))]
      apply Real.sqrt_le_sqrt
      exact (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)).trans (hnorm.trans (hcap t ht))
    exact hform test.shells hM g v v hlo test.selector test.selectorBound B (Real.sqrt cap) (G t)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hg hv
      (sqrt_sum_localized_shellGradient_le test.shells E test.zeroNotMem test.mask test.maskMeasurable test.maskBound (d t))
  change |∫ t in r..q, (work t).re| ≤ _
  calc
    _ ≤ ∫ t in r..q, |(work t).re| := intervalIntegral.abs_integral_le_integral_abs hrq
    _ ≤ ∫ t in r..q, coeff * G t :=
      intervalIntegral.integral_mono_on hrq
        ((Complex.continuous_re.comp_continuousOn hwork).abs.intervalIntegrable_of_Icc hrq)
        ((hG.intervalIntegrable_of_Icc hrq).const_mul coeff)
        (fun t ht => (Complex.abs_re_le_norm _).trans (hpoint t ht))
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hbudget hcoeff

set_option maxHeartbeats 1400000 in
/-- On the recurrent root clock, the signed low advecting work at the
    separated floor is bounded by an arbitrarily small multiple of the
    time integral of the same mask's energy and rescaled gradient. -/
theorem SolvesOn.exists_recurrent_floorLowFirstTransportWork_bound
    {T ν ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ {r q : ℝ}, 0 ≤ r → r ≤ q → q < T →
      ∀ {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
        (test : PeriodicRetainedTransitionTest K N E L),
      let floor := (scale ^ (1 / 5 : ℝ)) ^ (3 : ℕ) / 4
      let d (t : ℝ) (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then
        velocityFourierCoeff (fun x => u (x, t)) n else 0
      let f (t : ℝ) := periodicSolenoidalSectionSignal E test.zeroNotMem (d t)
      let m (t : ℝ) := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound (d t)
      let Q := periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
      let energy (t : ℝ) := ∑ i : Fin 3, (⟪Q (f t i), (f t i : PeriodicSignalL2)⟫_ℂ).re
      let gradient (t : ℝ) := ∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m t n i‖) ^ 2
      (scale ^ 2)⁻¹ * |test.floorLowFirstTransportWork floor u r q| ≤
        ε * (∫ t in r..q, energy t + (scale ^ 2)⁻¹ * gradient t) := by
  obtain ⟨Λ, hΛ, hpoint⟩ := hu.exists_recurrent_floor_low_first_localized_small_below
    (θ := 3 / 5) hν (by norm_num) hε
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale r q hr hrq hq K N E L test floor d f m Q energy gradient
  have hscale₀ : 0 ≤ scale := zero_le_one.trans (hΛ.trans hscale)
  have hfloor : floor ∈ Icc 0 (scale ^ (3 / 5 : ℝ)) := by
    have hpow : (scale ^ (1 / 5 : ℝ)) ^ (3 : ℕ) = scale ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hscale₀]
      norm_num
    change _ ≤ (scale ^ (1 / 5 : ℝ)) ^ (3 : ℕ) / 4 ∧ _
    dsimp only [floor]
    rw [hpow]
    have hnonneg := Real.rpow_nonneg hscale₀ (3 / 5 : ℝ)
    exact ⟨by positivity, by linarith only [hnonneg]⟩
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let work (t : ℝ) := test.floorLowFirstTransport floor (c t)
  let clock := (scale ^ 2)⁻¹
  have hclock : 0 ≤ clock := by dsimp only [clock]; positivity
  have hc : ∀ n, ContinuousOn (fun t => c t n) (Icc r q) :=
    fun n => (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) (Icc r q) := by
    by_cases hn : n ∈ retainedRegistryInputModes N E
    · simpa only [d, if_pos hn] using hc n
    · simpa only [d, if_neg hn] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := Icc r q))
  have hwork : ContinuousOn work (Icc r q) := (continuousOn_floorTransport_terms test floor c hc).2
  have henergy : ContinuousOn energy (Icc r q) := by
    refine continuousOn_finset_sum Finset.univ fun i _ => ?_
    have hf : ContinuousOn (fun t => (f t i : PeriodicSignalL2)) (Icc r q) :=
      continuous_subtype_val.comp_continuousOn (continuousOn_periodicSolenoidalSectionSignal E test.zeroNotMem d hd i)
    exact Complex.continuous_re.comp_continuousOn ((Q.continuous.comp_continuousOn hf).inner hf)
  have hgrad : ContinuousOn gradient (Icc r q) := by
    refine continuousOn_finset_sum E fun n _ => continuousOn_finset_sum Finset.univ fun i _ => ?_
    have hm := continuousOn_periodicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d hd n
    exact (continuousOn_const.mul (((continuous_apply i).comp_continuousOn hm).norm)).pow 2
  have hbound : ContinuousOn (fun t => ε * (energy t + clock * gradient t)) (Icc r q) :=
    continuousOn_const.mul (henergy.add (continuousOn_const.mul hgrad))
  change clock * |∫ t in r..q, (work t).re| ≤ _
  calc
    _ ≤ ∫ t in r..q, clock * ‖work t‖ := by
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs hrq).trans ?_) hclock
      exact intervalIntegral.integral_mono_on hrq
        ((Complex.continuous_re.comp_continuousOn hwork).abs.intervalIntegrable_of_Icc hrq)
        (hwork.norm.intervalIntegrable_of_Icc hrq) (fun _ _ => Complex.abs_re_le_norm _)
    _ ≤ ∫ t in r..q, ε * (energy t + clock * gradient t) :=
      intervalIntegral.integral_mono_on hrq (hwork.norm.intervalIntegrable_of_Icc hrq |>.const_mul clock)
        (hbound.intervalIntegrable_of_Icc hrq) fun t ht =>
          hpoint scale hscale floor hfloor t ⟨hr.trans ht.1, ht.2.trans_lt hq⟩ test.shells N E test.zeroNotMem
            test.mask test.maskMeasurable test.maskBound test.maskNonneg test.selector test.selectorBound
    _ = _ := by rw [intervalIntegral.integral_const_mul]

/-- The finite floor remainder carried by a selector on the retained section. -/
noncomputable def PeriodicRetainedTransitionTest.floorRemainderWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M r q : ℝ)
    (w : ℕ → ℕ → ℕ → (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector) → ℂ) : ℝ :=
  ∫ t in r..q, (⟪periodicFloorRemainderSourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.core w (velocityFourierCoeff (fun x => u (x, t))),
    normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re

/-- The signed mixed residual outside the core, over the full output list. -/
noncomputable def PeriodicRetainedTransitionTest.floorHighResidualWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M r q : ℝ) (second : Bool) : ℝ :=
  ∫ t in r..q, (⟪periodicFloorHighResidualSourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound second (periodicFloorOutsideCoreSelector test.core second test.selector)
    (velocityFourierCoeff (fun x => u (x, t))), normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re

/-- A floor-remainder crossing either reaches the two-low allocation or
    recovers fresh high residual inputs. Records at half the recovery
    frontier allow the queue to split the cluster by shell admission. -/
structure RetainedFloorResidualRegistry {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (r s M charge : ℝ) (N : ℕ) where
  deficit : ℝ
  deficit_pos : 0 < deficit
  frontier : ℝ
  frontier_pos : 0 < frontier
  packets : Finset OwnershipSpatialSourceIndex
  records : Finset (Finset OwnershipInputPacketIndex × ℝ)
  records_card : records.card ≤ 2 ^ (ownershipRegistryInputLabels packets).card
  records_first : ∀ e ∈ records, e.1 ⊆ ownershipRegistryInputLabels packets ∧ e.2 ∈ Ioc r s ∧
    hu.ownershipInputClusterPower e.1 e.2 = frontier ∧ ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < frontier
  record_of : ∀ P ⊆ ownershipRegistryInputLabels packets, ∀ t ∈ Ioc r s,
    hu.ownershipInputClusterPower P r < frontier → frontier ≤ hu.ownershipInputClusterPower P t →
    ∃ v ∈ Ioc r t, (P, v) ∈ records
  first_crossing : ∀ {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (marked : Finset OwnershipInputPacketIndex),
    test.RetainsAboveFloorInputs M deficit marked →
    ∀ {q τ lowTolerance : ℝ}, q ∈ Ioc r s → 0 ≤ lowTolerance → lowTolerance + 2 * charge ≤ τ →
    τ < |test.floorRemainderWork hu M r q test.selector| →
    ∃ t ∈ Ioo r q, |test.floorRemainderWork hu M r t test.selector| = τ ∧
      (∀ v ∈ Ico r t, |test.floorRemainderWork hu M r v test.selector| < τ) ∧
      (lowTolerance < |test.floorLowLowWork hu M r t| ∨
        ∃ second, charge ≤ |test.floorHighResidualWork hu M r t second| ∧
          ∃ P ⊆ ownershipRegistryInputLabels packets, P.Nonempty ∧
            (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩
              (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)).Nonempty) ∧
            ∃ v ∈ Ico r t, 2 * frontier ≤ hu.ownershipInputClusterPower P v)

set_option maxHeartbeats 2400000 in
theorem SolvesOn.exists_retainedTransition_floorResidual_registry
    {T ν r s M charge : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hcharge : 0 < charge) (N : ℕ) : Nonempty (RetainedFloorResidualRegistry hu r s M charge N) := by
  obtain ⟨deficit, hdeficit, sourceFrontier, hsource, J, sourceRecords, _, hsourceRecord, hcross⟩ :=
    hu.exists_floorRemainder_new_input_record_or_lowLow (ι := Unit) hν hr hrs hs hcharge N
  let frontier := sourceFrontier / 2
  obtain ⟨records, hcard, hrecords, hfind⟩ := hu.exists_finite_input_cluster_crossing_registry (frontier := frontier) hr hs
    (ownershipRegistryInputLabels J)
  refine ⟨⟨deficit, hdeficit, frontier, half_pos hsource, J, records, hcard, hrecords, hfind, ?_⟩⟩
  intro K E L test marked hretain q τ lowTolerance hq hlow hτ hbad
  obtain ⟨_, _, t, ht, hhit, hfirst, hresult⟩ :=
    hcross M K test.shells E test.zeroNotMem test.sectionCovered (fun k hk => (test.shellsBelow k hk).le)
      test.mask test.maskMeasurable test.maskBound test.maskSupported marked (fun j hj _ => hretain j hj)
      test.core test.coreMeasurable ({()} : Finset Unit) (fun _ => test.selector)
      (fun _ _ => test.selectorMeasurable) (fun _ _ => test.selectorBound)
      (fun _ => τ) (fun _ => lowTolerance) (fun _ _ => ⟨hlow, hτ⟩) hq (by simpa using hbad)
  refine ⟨t, ht, hhit, hfirst () (by simp), ?_⟩
  rcases hresult with hlow | ⟨second, hhigh, P, hP, hne, hcontact, hreset | ⟨v, hv, hrecord⟩⟩
  · exact Or.inl hlow
  · refine Or.inr ⟨second, hhigh, P, hP, hne, hcontact, r, ⟨le_rfl, ht.1⟩, ?_⟩
    simpa only [frontier, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hreset.1
  · refine Or.inr ⟨second, hhigh, P, hP, hne, hcontact, v, ⟨hv.1.le, hv.2⟩, ?_⟩
    simpa only [frontier, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using (hsourceRecord _ hrecord).2.2.1.ge

/-- The error after removing the above-floor, transport, and finite
    remainder terms of the signed retained test. -/
noncomputable def PeriodicRetainedTransitionTest.floorRemainderError
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M r q : ℝ) : ℝ :=
  |test.runningWork u r q - test.highInputWork hu M r q - test.floorLowFirstTransportWork M u r q -
    test.floorRemainderWork hu M r q test.selector|

set_option maxHeartbeats 1750000 in
/-- On the retained first-residual placement, the core deficit and
    phase-distance tail bound the error when replacing the low strip by
    the localized transport and finite floor remainder. -/
theorem SolvesOn.exists_retainedTransition_floorRemainder_error_bound {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (order : ℕ) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ {r q M L δ : ℝ}, 0 ≤ r → r ≤ q → q < T → 0 ≤ M → 0 < L → 0 ≤ δ →
      ∀ {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} (test : PeriodicRetainedTransitionTest K N E L),
      test.second = false → (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      (∀ k : ℕ, k < N + 2 → periodicDyadicBandModes (k : ℤ) ⊆ E) →
      test.CoreDeficitAt δ →
      let budget := Real.sqrt ((q - r) * (16 * (dissipationMeasure T ν 0 u (Ioc r q)).toReal / ν))
      |test.runningWork u r q - test.highInputWork hu M r q - test.floorLowFirstTransportWork M u r q -
        test.floorRemainderWork hu M r q test.selector| ≤
        C₁ * (C₀ * δ + C / L ^ order) * cellEnergy 0 u₀ *
          ((M * Real.sqrt M) * budget + (M ^ 2 * Real.sqrt M) * ((q - r) * Real.sqrt (cellEnergy 0 u₀))) := by
  obtain ⟨C₁, hC₁, C₀, hC₀, C, hC, hbound⟩ :=
    hu.exists_integral_recurrentFloor_highResidual_core_bound hν order
  refine ⟨C₁, hC₁, C₀, hC₀, C, hC, ?_⟩
  intro r q M L δ hr hrq hq hM hL hδ K N E test hsecond hKM hpad hdeficit budget
  obtain ⟨cover, hKcover, hcoverE, hcover⟩ := retainedRegistryInputModes_exists_padded_band_cover N
    test.sectionCovered hpad
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let P (t : ℝ) := normalizedFourierSourceAt hu zero_lt_one 0 t
  let floorPair (t : ℝ) : ℂ := ⟪periodicFloorMixedRegistrySourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound false test.selector (c t), P t⟫_ℂ
  let transport (t : ℝ) := test.floorLowFirstTransport M (c t)
  let remainder (t : ℝ) : ℂ := ⟪periodicFloorRemainderSourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.core test.selector (c t), P t⟫_ℂ
  have herror := hbound hr hrq hq K cover hKcover M hM hKM test.shells N E test.zeroNotMem
    hcoverE (fun n hn _ k hk => hcover n hn k hk) test.core test.coreMeasurable hL hδ
    test.mask test.maskMeasurable test.maskNonneg test.maskBound test.maskSupported
    (fun z hz w hzw hwz hnear _ => (hdeficit z hz w hzw hwz hnear).2)
    test.selector test.selectorMeasurable test.selectorBound
  change (∫ t in r..q, ‖floorPair t - transport t - remainder t‖) ≤ _ at herror
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc 0 q) := hu.continuousOn_velocityFourierCoeff hq n
  obtain ⟨hres, htrans⟩ := continuousOn_floorTransport_terms test M c hc
  have hlow : ContinuousOn (fun t => ⟪periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector (c t), P t⟫_ℂ) (Icc 0 q) :=
    (continuousOn_periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector test.selectorMeasurable test.selectorBound c hc).inner
        (hu.continuousOn_physicalPeriodicSource hq)
  have hfloorCont : ContinuousOn floorPair (Icc r q) := by
    refine ((hres.add hlow).mono (Icc_subset_Icc_left hr)).congr fun t ht => ?_
    have h := hu.retainedTransition_floor_source_pairing test ⟨hr.trans ht.1, ht.2.trans_lt hq⟩ hKM
    simpa only [hsecond, Bool.false_eq_true, if_false, floorPair, c, P, Pi.add_apply] using h
  have hremCont : ContinuousOn remainder (Icc r q) :=
    hu.continuousOn_floorRemainderSourcePairing hr hq M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.core test.coreMeasurable test.selector test.selectorMeasurable test.selectorBound
  have htransCont : ContinuousOn transport (Icc r q) := htrans.mono (Icc_subset_Icc_left hr)
  have hF := (Complex.continuous_re.comp_continuousOn hfloorCont).intervalIntegrable_of_Icc (μ := volume) hrq
  have hT := (Complex.continuous_re.comp_continuousOn htransCont).intervalIntegrable_of_Icc (μ := volume) hrq
  have hR := (Complex.continuous_re.comp_continuousOn hremCont).intervalIntegrable_of_Icc (μ := volume) hrq
  change IntervalIntegrable (fun t => (floorPair t).re) volume r q at hF
  change IntervalIntegrable (fun t => (transport t).re) volume r q at hT
  change IntervalIntegrable (fun t => (remainder t).re) volume r q at hR
  have hsplit := hu.mixedRegistryIntegral_eq_high_add_floor hr hrq hq K M hKM test.shells N test.shellsBelow E
    test.zeroNotMem test.sectionCovered test.shellsCovered test.mask test.maskMeasurable test.maskBound
    test.maskSupported test.second test.selector test.selectorMeasurable test.selectorBound
  change test.runningWork u r q = test.highInputWork hu M r q + (∫ t in r..q,
    (⟪periodicFloorMixedRegistrySourceTest M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.second test.selector (c t), P t⟫_ℂ).re) at hsplit
  rw [hsecond] at hsplit
  change test.runningWork u r q = test.highInputWork hu M r q + (∫ t in r..q, (floorPair t).re) at hsplit
  rw [hsplit, add_sub_cancel_left, PeriodicRetainedTransitionTest.floorLowFirstTransportWork,
    PeriodicRetainedTransitionTest.floorRemainderWork]
  change |(∫ t in r..q, (floorPair t).re) - (∫ t in r..q, (transport t).re) - (∫ t in r..q, (remainder t).re)| ≤ _
  rw [← intervalIntegral.integral_sub hF hT, ← intervalIntegral.integral_sub (hF.sub hT) hR]
  simp_rw [← Complex.sub_re]
  exact ((intervalIntegral.abs_integral_le_integral_abs hrq).trans
    (intervalIntegral.integral_mono_on hrq
      ((Complex.continuous_re.comp_continuousOn ((hfloorCont.sub htransCont).sub hremCont)).abs.intervalIntegrable_of_Icc hrq)
      (((hfloorCont.sub htransCont).sub hremCont).norm.intervalIntegrable_of_Icc hrq)
      (fun _ _ => Complex.abs_re_le_norm _))).trans herror

set_option maxHeartbeats 1900000 in
/-- Use the Leray budget of the whole regular block to choose one width
    and amplitude for its floor error. The choice works for every prefix,
    including the first crossing chosen later by the queue. -/
theorem SolvesOn.exists_retainedTransition_floorError_collars {T ν r s M ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hM : 0 ≤ M) (hε : 0 < ε)
    (order : ℕ) (horder : 0 < order) :
    ∃ width ≥ (1 : ℝ), ∃ amplitude ≥ (0 : ℝ),
      ∀ {L A : ℝ}, width ≤ L → amplitude ≤ A →
      ∀ {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} (test : PeriodicRetainedTransitionTest K N E L),
      test.second = false → (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      (∀ k : ℕ, k < N + 2 → periodicDyadicBandModes (k : ℤ) ⊆ E) →
      test.CoreDeficitAt (Real.exp (-(A * Real.exp (-3)))) →
      ∀ q ∈ Icc r s, test.floorRemainderError hu M r q ≤ ε := by
  obtain ⟨C₁, hC₁, C₀, hC₀, C, hC, hbound⟩ :=
    hu.exists_retainedTransition_floorRemainder_error_bound hν order
  let energy := cellEnergy 0 u₀
  have henergy : 0 ≤ energy := cellEnergy_nonneg _ _
  let X := C₁ * energy * ((M * Real.sqrt M) * Real.sqrt ((s - r) * (16 * (energy / 2) / ν)) +
    (M ^ 2 * Real.sqrt M) * ((s - r) * Real.sqrt energy))
  have hX : 0 ≤ X := by dsimp only [X]; positivity [sub_nonneg.mpr hrs]
  let δ := ε / (2 * (X + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let width := max 1 (C / δ + 1)
  have hwidth : 1 ≤ width := le_max_left _ _
  have hSlope : 0 < Real.exp (-3) := Real.exp_pos _
  have hlin : Tendsto (fun a : ℝ => a * Real.exp (-3)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b / Real.exp (-3))] with a ha
    exact (div_le_iff₀ hSlope).mp ha
  have hdecay : Tendsto (fun a : ℝ => C₀ * Real.exp (-(a * Real.exp (-3)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul C₀
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp ((tendsto_order.mp hdecay).2 δ hδ)
  refine ⟨width, hwidth, max 0 a₀, le_max_left _ _, ?_⟩
  intro L A hL hA K N E test hsecond hKM hpad hdeficit q hq
  have hL₁ : 1 ≤ L := hwidth.trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hlarge : C / δ < L := (lt_add_one _).trans_le ((le_max_right _ _).trans hL)
  have hpow : L ≤ L ^ order := by
    simpa only [pow_one] using pow_le_pow_right₀ hL₁ (Nat.succ_le_iff.mpr horder)
  have htail : C / L ^ order ≤ δ :=
    (div_le_div_of_nonneg_left hC hL₀ hpow).trans
      ((div_lt_iff₀ hL₀).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hlarge)).le
  have hsmall : C₀ * Real.exp (-(A * Real.exp (-3))) ≤ δ := (ha₀ A ((le_max_right _ _).trans hA)).le
  let μ := dissipationMeasure T ν 0 u
  have hμ : (μ (Ioc r q)).toReal ≤ energy / 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (subset_univ (Ioc r q))).trans (dissipationMeasure_univ_le hu hν.le 0))).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hlen : q - r ≤ s - r := sub_le_sub_right hq.2 r
  have htime : Real.sqrt ((q - r) * (16 * (μ (Ioc r q)).toReal / ν)) ≤
      Real.sqrt ((s - r) * (16 * (energy / 2) / ν)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul hlen (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ (by norm_num)) hν.le)
      (by positivity) (sub_nonneg.mpr hrs)
  have herr := hbound hr hq.1 (hq.2.trans_lt hs) hM hL₀ (Real.exp_nonneg _) test hsecond hKM hpad hdeficit
  calc
    _ ≤ _ := herr
    _ ≤ C₁ * (C₀ * Real.exp (-(A * Real.exp (-3))) + C / L ^ order) * energy *
        ((M * Real.sqrt M) * Real.sqrt ((s - r) * (16 * (energy / 2) / ν)) +
         (M ^ 2 * Real.sqrt M) * ((s - r) * Real.sqrt energy)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left htime (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg _)) (by positivity)))
        (by positivity)
    _ = X * (C₀ * Real.exp (-(A * Real.exp (-3))) + C / L ^ order) := by dsimp only [X]; ring
    _ ≤ X * (δ + δ) := mul_le_mul_of_nonneg_left (add_le_add hsmall htail) hX
    _ ≤ (X + 1) * (δ + δ) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = ε := by dsimp only [δ]; field_simp; ring

/-- The first residual slot of its own transition test lies outside the core. -/
theorem PeriodicRetainedTransitionTest.selector_zero_on_first_core
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (hsecond : test.second = false)
    (a b c : ℕ) (z : PacketTriple) (hz : ((a : ℤ), z.1) ∈ test.core) :
    test.selector a b c z = 0 := by
  by_contra hw
  have hmem := (PeriodicConvectionCollarRegions.mem_ofCoreExterior_transition L test.second test.core test.exterior
    test.coreMeasurable test.exteriorMeasurable a b c z).mp (test.selectorSupported a b c z hw)
  exact (by simpa only [hsecond, Bool.false_eq_true, if_false] using hmem.2 : ((a : ℤ), z.1) ∉ test.core) hz

/-- The far-output selector restricted to the specified residual slot
    outside the actual core. -/
noncomputable def PeriodicRetainedTransitionTest.floorFarResidualSelector
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (M : ℝ) (second : Bool) :
    ℕ → ℕ → ℕ → PacketTriple → ℂ :=
  periodicFloorOutsideCoreSelector test.core second (periodicFloorFarOutputSelector M test.selector)

private theorem farResidualSelector_bounds {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (M : ℝ) (second : Bool) :
    (∀ k l m, Measurable (test.floorFarResidualSelector M second k l m)) ∧
    (∀ k l m z, ‖test.floorFarResidualSelector M second k l m z‖ ≤ 1) := by
  let w := periodicFloorFarOutputSelector M test.selector
  have hm (k l m : ℕ) : Measurable (w k l m) := by
    change Measurable (fun z : PacketTriple => if (2 : ℝ) ^ m < 64 * M then 0 else test.selector k l m z)
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [h, test.selectorMeasurable]
  have hb (k l m : ℕ) (z : PacketTriple) : ‖w k l m z‖ ≤ 1 := by
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [w, periodicFloorFarOutputSelector, h, test.selectorBound]
  refine ⟨fun k l m => (hm k l m).indicator ?_, fun k l m z => (norm_indicator_le_norm_self _ _).trans (hb k l m z)⟩
  apply MeasurableSet.compl
  cases second
  · exact test.coreMeasurable.preimage (measurable_const.prodMk measurable_fst)
  · exact test.coreMeasurable.preimage (measurable_const.prodMk (measurable_fst.comp measurable_snd))

/-- The signed far-output work of one residual slot. Its residual inputs
    have physical frequency strictly above four times the floor. -/
noncomputable def PeriodicRetainedTransitionTest.floorFarResidualWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M r q : ℝ) (second : Bool) : ℝ :=
  ∫ t in r..q, (⟪periodicFloorHighResidualSourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound second (test.floorFarResidualSelector M second)
    (velocityFourierCoeff (fun x => u (x, t))) (4 * M), normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re

set_option maxHeartbeats 1200000 in
/-- On far outputs, the two-low pairing vanishes and the remaining signed
    work is the sum of the two separated high residual tests. -/
theorem SolvesOn.retainedTransition_farFloorWork_eq_residuals {T ν r q M L : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T) (hM : 0 ≤ M)
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} (test : PeriodicRetainedTransitionTest K N E L) :
    test.floorRemainderWork hu M r q (periodicFloorFarOutputSelector M test.selector) =
      test.floorFarResidualWork hu M r q true + test.floorFarResidualWork hu M r q false := by
  let w := periodicFloorFarOutputSelector M test.selector
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let F (t : ℝ) := normalizedFourierSourceAt hu zero_lt_one 0 t
  let R (second : Bool) (t : ℝ) :=
    (⟪periodicFloorHighResidualSourceTest M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound second (test.floorFarResidualSelector M second) (c t) (4 * M), F t⟫_ℂ).re
  have hR (second : Bool) : IntervalIntegrable (R second) volume r q := by
    obtain ⟨hm, hb⟩ := farResidualSelector_bounds test M second
    exact ((Complex.continuous_re.comp_continuousOn
      ((continuousOn_periodicFloorHighResidualSourceTest M test.shells N E test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound second (test.floorFarResidualSelector M second) hm hb c
        (fun n => hu.continuousOn_velocityFourierCoeff hq n) (4 * M)).inner
        (hu.continuousOn_physicalPeriodicSource hq))).mono (Icc_subset_Icc_left hr)).intervalIntegrable_of_Icc hrq
  have hw (k l m : ℕ) : Measurable (w k l m) := by
    change Measurable (fun z : PacketTriple => if (2 : ℝ) ^ m < 64 * M then 0 else test.selector k l m z)
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [h, test.selectorMeasurable]
  have hw₁ (k l m : ℕ) (z : PacketTriple) : ‖w k l m z‖ ≤ 1 := by
    by_cases h : (2 : ℝ) ^ m < 64 * M <;> simp [w, periodicFloorFarOutputSelector, h, test.selectorBound]
  change _ = (∫ t in r..q, R true t) + ∫ t in r..q, R false t
  rw [← intervalIntegral.integral_add (hR true) (hR false)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hrq] at ht
  have h := hu.floorRemainderSourceTest_pairing_eq_separated_of_far_output
    ⟨hr.trans ht.1, ht.2.trans_lt hq⟩ hM K test.shells N E test.zeroNotMem test.mask test.maskMeasurable
    test.maskBound test.maskSupported test.core test.coreMeasurable w hw hw₁ (fun _ _ _ _ _ _ hm _ => if_pos hm)
  exact (congrArg Complex.re h).trans (Complex.add_re _ _)

/-- At a first floor remainder crossing, charge goes to a far residual
    or to a near-floor cluster with an earlier input record. -/
def PeriodicRetainedTransitionTest.FloorRemainderCrossing
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M minimumCharge r q τ frontier : ℝ)
    (labels : Finset OwnershipInputPacketIndex) (records : Finset (Finset OwnershipInputPacketIndex × ℝ)) : Prop :=
  ∃ t ∈ Ioo r q, |test.floorRemainderWork hu M r t test.selector| = τ ∧
    (∀ v ∈ Ico r t, |test.floorRemainderWork hu M r v test.selector| < τ) ∧
    ((∃ second, minimumCharge / 2 ≤ |test.floorFarResidualWork hu M r t second|) ∨
      ∃ P ⊆ labels, P.Nonempty ∧
        (∀ j ∈ P, (ownershipInputPacketModes j ∩
          (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ 4096 * M)).Nonempty) ∧
        (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ v ∈ Ioo r t, (P, v) ∈ records))

set_option maxHeartbeats 1650000 in
/-- The packet list and first-crossing records for the floor remainder can
    be fixed before the test selector and the collar parameters. -/
theorem SolvesOn.exists_retainedTransition_floorRemainder_registry
    {T ν r s M minimumCharge : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hM : 0 ≤ M) (hminimum : 0 < minimumCharge) (N : ℕ) :
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ labels.card ∧
      (∀ e ∈ records, e.1 ⊆ labels ∧ e.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower e.1 e.2 = frontier ∧
        ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < frontier) ∧
      ∀ {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L),
      ∀ {q τ : ℝ}, q ∈ Ioc r s → 2 * minimumCharge ≤ τ →
      τ < |test.floorRemainderWork hu M r q test.selector| →
      test.FloorRemainderCrossing hu M minimumCharge r q τ frontier labels records := by
  obtain ⟨frontier, hfrontier, J, records, hcard, hrec, hinput⟩ :=
    hu.exists_floorNearOutput_input_crossing_registry hν hr hrs hs hminimum hM N
  refine ⟨frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro K E L test q τ hq hτ hbad
  obtain ⟨_, _, t, ht, hhit, hfirst⟩ := hu.exists_first_floorRemainderRegistry_crossing
    hr hq.1.le (hq.2.trans_lt hs) M test.shells N E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
    test.core test.coreMeasurable ({()} : Finset Unit) (fun _ => test.selector)
    (fun _ _ => test.selectorMeasurable) (fun _ _ => test.selectorBound) (fun _ => τ)
    (fun _ _ => (mul_pos (by norm_num) hminimum).trans_le hτ) ⟨(), by simp, hbad⟩
  refine ⟨t, ht, hhit, hfirst () (by simp), ?_⟩
  let far := periodicFloorFarOutputSelector M test.selector
  by_cases hfar : minimumCharge ≤ |test.floorRemainderWork hu M r t far|
  · left
    have hsplit := hu.retainedTransition_farFloorWork_eq_residuals hr ht.1.le (ht.2.trans (hq.2.trans_lt hs)) hM test
    change minimumCharge ≤ |test.floorRemainderWork hu M r t (periodicFloorFarOutputSelector M test.selector)| at hfar
    have hadd := (hfar.trans_eq (congrArg abs hsplit)).trans (abs_add_le _ _)
    by_contra! hsmall
    linarith only [hadd, hsmall true, hsmall false]
  · right
    have hnear := hu.floorRemainder_nearOutput_charge_of_small_far_work hr ht.1.le (ht.2.trans (hq.2.trans_lt hs))
      test.shells N E test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.core test.coreMeasurable
      test.selector test.selectorMeasurable test.selectorBound hhit.ge (lt_of_not_ge hfar)
    have hch : minimumCharge ≤ |test.floorRemainderWork hu M r t (periodicFloorNearOutputSelector M test.selector)| :=
      (show minimumCharge ≤ τ - minimumCharge by linarith only [hτ]).trans hnear.le
    exact hinput K test.shells E test.zeroNotMem test.sectionCovered (fun k hk => (test.shellsBelow k hk).le)
      test.mask test.maskMeasurable test.maskBound test.maskSupported test.core test.coreMeasurable test.selector
      test.selectorMeasurable test.selectorBound ⟨ht.1, ht.2.le.trans hq.2⟩ le_rfl hch

set_option maxHeartbeats 1650000 in
/-- Once above-floor work, low transport, and the core error fit the
    budget, the first remainder crossing yields either a charged far
    residual or an earlier near-floor input record. -/
theorem SolvesOn.exists_retainedTransition_floorRemainder_record_or_far_residual
    {T ν r s M minimumCharge : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hM : 0 ≤ M) (hminimum : 0 < minimumCharge) (N order : ℕ) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ labels.card ∧
      (∀ e ∈ records, e.1 ⊆ labels ∧ e.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower e.1 e.2 = frontier ∧
        ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < frontier) ∧
      ∀ {K : Finset ℤ} {E : Finset WaveVector} {L δ : ℝ} (test : PeriodicRetainedTransitionTest K N E L),
      0 < L → 0 ≤ δ → test.second = false → (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      (∀ k : ℕ, k < N + 2 → periodicDyadicBandModes (k : ℤ) ⊆ E) → test.CoreDeficitAt δ →
      ∀ {q τ : ℝ}, q ∈ Ioc r s → 2 * minimumCharge ≤ τ →
      let budget := Real.sqrt ((q - r) * (16 * (dissipationMeasure T ν 0 u (Ioc r q)).toReal / ν))
      let error := C₁ * (C₀ * δ + C / L ^ order) * cellEnergy 0 u₀ *
        ((M * Real.sqrt M) * budget + (M ^ 2 * Real.sqrt M) * ((q - r) * Real.sqrt (cellEnergy 0 u₀)))
      τ + |test.highInputWork hu M r q| + |test.floorLowFirstTransportWork M u r q| + error <
        test.runningWork u r q →
      test.FloorRemainderCrossing hu M minimumCharge r q τ frontier labels records := by
  obtain ⟨C₁, hC₁, C₀, hC₀, C, hC, herror⟩ := hu.exists_retainedTransition_floorRemainder_error_bound hν order
  obtain ⟨frontier, hfrontier, J, records, hcard, hrec, hinput⟩ :=
    hu.exists_retainedTransition_floorRemainder_registry hν.le hr hrs hs hM hminimum N
  refine ⟨C₁, hC₁, C₀, hC₀, C, hC, frontier, hfrontier, J, records, hcard, hrec, ?_⟩
  intro K E L δ test hL hδ hsecond hKM hpad hdeficit q τ hq hτ budget error hcharge
  have hres := herror hr hq.1.le (hq.2.trans_lt hs) hM hL hδ test hsecond hKM hpad hdeficit
  change |test.runningWork u r q - test.highInputWork hu M r q - test.floorLowFirstTransportWork M u r q -
    test.floorRemainderWork hu M r q test.selector| ≤ error at hres
  have hbad : τ < |test.floorRemainderWork hu M r q test.selector| := by
    linarith only [hcharge, (le_abs_self _).trans hres, le_abs_self (test.highInputWork hu M r q),
      le_abs_self (test.floorLowFirstTransportWork M u r q),
      le_abs_self (test.floorRemainderWork hu M r q test.selector)]
  exact hinput test hq hτ hbad

end NavierStokes
