import PeriodicRecurrentBandExit
import PeriodicRecurrentMaskEndpoints
import PeriodicAffineChartContinuation
import PeriodicStrainRegeneration
import PeriodicSmoothFloorTaylorChart

/-!
# Calibrated band exits on recurrent blocks

One late regular reset excludes the fixed Leray payment throughout its
remaining tail. The selected recurrent blocks retain the actual Fourier
exit, its signed transition test, and the preassigned input registries.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

/-- The data returned by the calibrated queue at a terminal Fourier visit. -/
structure RecurrentBlockBandExit {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (r s scale B floor charge detector testConstant aboveTestConstant : ℝ)
    (seeds : Finset WaveVector) where
  time : ℝ
  time_mem : time ∈ Ioo r s
  scale_ge_one : 1 ≤ scale
  charge_pos : 0 < charge
  shells : Finset ℤ
  shell_range : ∀ k : ℤ, k ∈ shells ↔ 0 < k ∧ floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ B * scale
  seed_shells : ∀ n ∈ seeds, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ shells
  width : ℝ
  width_ge_one : 1 ≤ width
  cutoff : ℕ
  cutoff_covers_band : B * scale ≤ 4 * periodicDyadicScale ((cutoff + 3 : ℕ) : ℤ)
  cutoff_bound : 4 * periodicDyadicScale ((cutoff + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale)
  frontier : ℝ
  frontier_pos : 0 < frontier
  frontier_eq : frontier = recurrentInputRegistryFrontier u r s (charge / 4 / scale)
    (testConstant * periodicDyadicScale ((cutoff + 3 : ℕ) : ℤ) ^ 5) / 2
  labels : Finset OwnershipInputPacketIndex
  records : Finset FloorTaylorEvent
  records_card : records.card ≤ 2 ^ labels.card
  records_first : ∀ e ∈ records, e.1 ⊆ labels ∧ e.2 ∈ Ioc r s ∧
    hu.ownershipInputClusterPower e.1 e.2 = frontier ∧ ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < frontier
  retainedInputs : Finset WaveVector
  earlier_input : EarlierOutsideRootBandInputEvent labels records (fun P => hu.ownershipInputClusterPower P r)
    retainedInputs r frontier floor (B * scale) time
  velocityTest : OneSidedInputVelocityTest labels u r time frontier floor (B * scale)
    (4 * periodicDyadicScale ((cutoff + 3 : ℕ) : ℤ))
  floorFrontier : ℝ
  floor_frontier_pos : 0 < floorFrontier
  floorLabels : Finset OwnershipInputPacketIndex
  floorRecords : Finset FloorTaylorEvent
  floor_records_card : floorRecords.card ≤ 2 ^ floorLabels.card
  floor_records_first : ∀ e ∈ floorRecords, e.1 ⊆ floorLabels ∧ e.2 ∈ Ioc r s ∧
    hu.ownershipInputClusterPower e.1 e.2 = floorFrontier ∧ ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < floorFrontier
  aboveFloorRegistry : RetainedAboveFloorRegistry hu r s (max 0 floor) (charge / 16 / scale) (cutoff + 3)
  above_floor_bound : aboveFloorRegistry.bound = aboveTestConstant * periodicDyadicScale ((cutoff + 3 : ℕ) : ℤ) ^ 5
  floorResidualRegistry : RetainedFloorResidualRegistry hu r s (max 0 floor) ((charge / 8 / scale) / 4) (cutoff + 3)
  transportRegistry : RetainedFloorTransportRegistry hu r s (charge / 16 / scale) (cutoff + 3)
  taylorTolerance : ℝ
  taylorTolerance_pos : 0 < taylorTolerance
  taylorTolerance_le : taylorTolerance ≤ charge / 32 / scale
  taylorRegistry : RetainedFloorTaylorRegistry hu r s (max 0 floor) scale⁻¹ taylorTolerance (cutoff + 3)
  chartRegistry : RetainedFloorChartRegistry hu r s (max 0 floor) scale⁻¹ taylorTolerance (cutoff + 3)
  taylorChart : FloorTaylorChart r s scale⁻¹
  taylorFrame : ℝ → Space ≃L[ℝ] Space
  taylor_frame_eq : taylorFrame r = ContinuousLinearEquiv.refl ℝ Space
  taylor_chart_eq : SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity (max 0 floor) (fun x => u (x, t)))
    1 taylorChart.center taylorFrame (Icc r s)
  taylor_frame_det : ∀ t ∈ Icc r s, (spatialFrameMatrix (taylorFrame t).toContinuousLinearMap).det = 1
  taylorActive : Finset FloorTaylorEvent
  sectionModes : Finset WaveVector
  seeds_in_section : seeds ⊆ sectionModes
  section_padded : ∀ k : ℕ, k < cutoff + 3 + 2 → periodicDyadicBandModes (k : ℤ) ⊆ sectionModes
  section_reflect : ∀ n, -n ∈ sectionModes ↔ n ∈ sectionModes
  transition : PeriodicRetainedTransitionTest shells (cutoff + 3) sectionModes width
  mask_reflect : ∀ k x n, transition.mask (k, (x, -n)) = transition.mask (k, (x, n))
  transition_charge : charge / 4 / scale ≤ transition.runningWork u r time
  prefix_energy : ∀ t ∈ Icc r time, scale * (transition.maskEnergy u t + ν * transition.maskDissipation u r t) ≤ detector
  amplitude : ℝ
  amplitude_nonneg : 0 ≤ amplitude
  core_deficit : transition.CoreDeficitAt (Real.exp (-(amplitude * Real.exp (-3))))
  above_floor_route : aboveFloorRegistry.WorkWithinToleranceOrBandExit transition floor (B * scale) time
  transport_route : transportRegistry.WorkWithinToleranceOrExit transition (max 0 floor) floor (B * scale) time taylorActive
  transport_unmarked_route :
    transportRegistry.UnmarkedWorkWithinToleranceOrExit transition (max 0 floor) floor (B * scale) time taylorActive
  transport_marked_localization : ∀ lowSecond {a t : ℝ}, r ≤ a → a ≤ t → t ≤ time →
    |transition.floorTransportMarkedWorkInPlacement hu (max 0 floor) a t transportRegistry.packets
        (transportRegistry.markedHighInputs shells sectionModes (max 0 floor) taylorActive) lowSecond -
      transition.floorTransportLocalizedMarkedWorkInPlacement hu (max 0 floor) a t transportRegistry.packets
        (transportRegistry.markedHighInputs shells sectionModes (max 0 floor) taylorActive) lowSecond| ≤ taylorTolerance
  taylor_route : transition.second = false → ∀ t ∈ Icc r time,
    |transition.floorTaylorUnmarkedWork (M := max 0 floor) hu taylorChart taylorRegistry.packets
      (floorTaylorQueueMarks taylorActive) t| ≤ taylorTolerance
  chart_route : transition.second = false → ∀ part t, t ∈ Icc r time →
    |transition.floorChartUnmarkedWork hu part (max 0 floor) taylorChart.center taylorChart.cutoff chartRegistry.packets
      (floorTaylorQueueMarks taylorActive) r t| ≤ taylorTolerance
  floor_residual_route : transition.second = false → floorResidualRegistry.WorkWithinToleranceOrExit transition floor
    (B * scale) time (charge / 8 / scale) ((charge / 8 / scale) / 2)
  floor_route : transition.second = false →
    transition.floorRemainderError hu (max 0 floor) r time ≤ charge / 32 / scale ∧
      (|transition.highInputWork hu (max 0 floor) r time| +
          |transition.floorLowFirstTransportWork (max 0 floor) u r time| + charge / 32 / scale < charge / 8 / scale →
        transition.FloorRemainderCrossing hu (max 0 floor) ((charge / 8 / scale) / 2) r time
          (charge / 8 / scale) floorFrontier floorLabels floorRecords)

theorem RecurrentBlockBandExit.transport_marked_residual_small
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hsecond : e.transition.second = false) {a q : ℝ} (ha : r ≤ a) (haq : a ≤ q) (hq : q ≤ e.time) :
    |e.transition.floorTransportMarkedWorkInPlacement hu (max 0 floor) a q e.transportRegistry.packets
      (e.transportRegistry.markedHighInputs e.shells e.sectionModes (max 0 floor) e.taylorActive) true| ≤ e.taylorTolerance := by
  simpa only [e.transition.floorTransportLocalizedMarkedWorkInPlacement_true_eq_zero hu _ a q _ _ hsecond, sub_zero] using
    e.transport_marked_localization true ha haq hq

/-- Recombine the raw transport work from the queue remainder and
    its localized marked contribution on any subinterval. -/
theorem RecurrentBlockBandExit.transport_localized_balance
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    {a q : ℝ} (ha : r ≤ a) (haq : a ≤ q) (hq : q ≤ e.time) :
    let M := max 0 floor
    let packets := e.transportRegistry.packets
    let marked := e.transportRegistry.markedHighInputs e.shells e.sectionModes M e.taylorActive
    |e.transition.floorTransportResidualWork M u a q - e.transition.floorTransportUnmarkedWork hu M a q packets marked -
      e.transition.floorTransportLocalizedMarkedWork hu M a q packets marked| ≤ 2 * e.taylorTolerance :=
  e.transition.abs_floorTransportResidualWork_sub_unmarked_sub_localizedMarkedWork_le hu _ a q _ _ _
    (fun lowSecond => e.transport_marked_localization lowSecond ha haq hq)

/-- When the unmarked transport stays within tolerance, the localized
    marked contribution accounts for the raw work up to the two prefix
    tolerances and the replacement error. -/
theorem RecurrentBlockBandExit.abs_transportWork_sub_localized_le_of_unmarked_within_tolerance
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hr : 0 ≤ r) (hs : s < T) {a q : ℝ} (ha : r ≤ a) (haq : a ≤ q) (hq : q ≤ e.time) :
    let M := max 0 floor
    let packets := e.transportRegistry.packets
    let marked := e.transportRegistry.markedHighInputs e.shells e.sectionModes M e.taylorActive
    let unmarked (v w : ℝ) := e.transition.floorTransportUnmarkedWork hu M v w packets marked
    (∀ t ∈ Icc r e.time, |unmarked r t| ≤ charge / 16 / scale) →
      |e.transition.floorTransportResidualWork M u a q -
        e.transition.floorTransportLocalizedMarkedWork hu M a q packets marked| ≤
        2 * (charge / 16 / scale) + 2 * e.taylorTolerance := by
  intro M packets marked unmarked hprefix
  have hdiff : unmarked a q = unmarked r q - unmarked r a :=
    e.transition.floorTransportUnmarkedWork_eq_prefix_sub (M := M) hu packets marked hr ha haq
      (hq.trans_lt (e.time_mem.2.trans hs))
  have hunmarked : |unmarked a q| ≤ 2 * (charge / 16 / scale) := by
    rw [hdiff]
    have htriangle : |unmarked r q - unmarked r a| ≤ |unmarked r q| + |unmarked r a| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (unmarked r q) 0 (unmarked r a)
    exact htriangle.trans ((add_le_add (hprefix q ⟨ha.trans haq, hq⟩)
      (hprefix a ⟨ha, haq.trans hq⟩)).trans_eq (by ring))
  let raw := e.transition.floorTransportResidualWork M u a q
  let localized := e.transition.floorTransportLocalizedMarkedWork hu M a q packets marked
  have herror : |raw - unmarked a q - localized| ≤ 2 * e.taylorTolerance := e.transport_localized_balance ha haq hq
  change |raw - localized| ≤ _
  rw [show raw - localized = unmarked a q + (raw - unmarked a q - localized) by ring]
  exact (abs_add_le _ _).trans (add_le_add hunmarked herror)

/-- All active mask frequencies lie in the same retained input section
    used to split the signed work. -/
theorem RecurrentBlockBandExit.activeBands_subset_retainedInput
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds) :
    ∀ k ∈ e.shells, periodicDyadicBandModes k ⊆ retainedRegistryInputModes (e.cutoff + 3) e.sectionModes := by
  intro k hk n hn
  exact Finset.mem_filter.mpr ⟨e.transition.sectionCovered k hk hn,
    (mem_periodicDyadicBandModes.mp hn).2.le.trans (((e.shell_range k).mp hk).2.2.trans e.cutoff_covers_band)⟩

/-- The cut velocity in the floor work inherits the first-crossing
    energy cap throughout the prefix of the same test. -/
theorem RecurrentBlockBandExit.retainedInput_energy_le
    {T ν r s scale B floor charge detector testConstant aboveTestConstant t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 ≤ ν) (ht : t ∈ Icc r e.time) (ht₀ : t ∈ Ico 0 T) :
    let D := retainedRegistryInputModes (e.cutoff + 3) e.sectionModes
    let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let f := periodicSolenoidalSectionSignal e.sectionModes e.transition.zeroNotMem d
    let Q := periodicDyadicAmbientAntiWick e.transition.mask e.transition.maskMeasurable e.transition.maskBound
    (∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re) ≤ detector / scale := by
  dsimp only
  rw [hu.retainedTransition_cutEnergy_eq ht₀ e.transition e.activeBands_subset_retainedInput]
  apply (le_div_iff₀ (zero_lt_one.trans_le e.scale_ge_one)).mpr
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans e.scale_ge_one)) (e.prefix_energy t ht)
  exact le_add_of_nonneg_right (mul_nonneg hν (e.transition.maskDissipation_nonneg u ht.1))

private theorem RecurrentBlockBandExit.norm_retainedInput_receiver_le
    {T ν r s scale B floor charge detector testConstant aboveTestConstant t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 ≤ ν) (ht : t ∈ Icc r e.time) (ht₀ : t ∈ Ico 0 T) (j : Fin 3) :
    let D := retainedRegistryInputModes (e.cutoff + 3) e.sectionModes
    let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
    ‖periodicLerayLocalizedSectionSignal e.sectionModes e.transition.zeroNotMem e.transition.mask e.transition.maskMeasurable
      e.transition.maskBound d j‖ ≤ Real.sqrt (detector / scale) := by
  intro D d
  let test := e.transition
  let v := periodicLerayLocalizedSectionSignal e.sectionModes test.zeroNotMem test.mask test.maskMeasurable test.maskBound d
  have hquad := sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic e.sectionModes test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound test.maskNonneg d
  have hsq := (Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ j)).trans
    (hquad.trans (e.retainedInput_energy_le hν ht ht₀))
  exact Real.le_sqrt_of_sq_le hsq

set_option maxHeartbeats 2200000 in
/-- The marked Taylor estimate uses the retained energy cap and the physical
    floor. Its constant is independent of both Fourier cutoffs. -/
theorem exists_recurrentBlockBandExit_markedTaylor_decay_bound :
    ∃ C > (0 : ℝ), ∀ {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
      {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
      {seeds : Finset WaveVector}
      (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds),
      0 < ν → 0 ≤ r → s < T → 0 < detector → 1 ≤ max 0 floor → max 0 floor ≤ scale ^ (3 / 5 : ℝ) →
      ∀ (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex),
      ∀ {a b : ℝ}, r ≤ a → a ≤ b → b ≤ e.time →
        ν * |e.transition.floorTaylorMarkedWork hu (max 0 floor) e.taylorChart.center e.taylorChart.cutoff
          J marked a b| ≤
          C * Real.sqrt detector * scale ^ (-(13 / 10 : ℝ)) * (dissipationMeasure T ν 0 u (Ioc a b)).toReal := by
  obtain ⟨C, hC, hsource⟩ := exists_norm_floorTaylorSourceTest_le_floor_power
  refine ⟨8 * C, by positivity, ?_⟩
  intro T ν r s scale B floor charge detector testConstant aboveTestConstant u₀ u p hu seeds
    e hν hr hs hdet hM hfloor J marked a b ha hab hb
  let test := e.transition
  let chart := e.taylorChart
  let M := max 0 floor
  let V := Real.sqrt (detector / scale)
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hR : 0 < scale⁻¹ := inv_pos.mpr hscale
  have hpow : M ^ (7 : ℕ) ≤ scale ^ (21 / 5 : ℝ) := by
    refine (pow_le_pow_left₀ (le_max_left 0 floor) hfloor 7).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hscale.le]
    norm_num
  have hscale' : scale ^ (21 / 5 : ℝ) * (scale⁻¹) ^ 5 * V =
      Real.sqrt detector * scale ^ (-(13 / 10 : ℝ)) := by
    have hpowR : (scale⁻¹) ^ (5 : ℕ) = scale ^ (-(5 : ℝ)) := by
      rw [← Real.rpow_natCast, Real.inv_rpow hscale.le]
      exact (Real.rpow_neg hscale.le _).symm
    have hinvSqrt : (Real.sqrt scale)⁻¹ = scale ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hscale.le]
    dsimp only [V]
    rw [Real.sqrt_div hdet.le, div_eq_mul_inv (Real.sqrt detector) (Real.sqrt scale), hpowR, hinvSqrt]
    calc
      _ = Real.sqrt detector * ((scale ^ (21 / 5 : ℝ) * scale ^ (-(5 : ℝ))) * scale ^ (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hscale, ← Real.rpow_add hscale]; norm_num
  let cost := 8 * C * Real.sqrt detector * scale ^ (-(13 / 10 : ℝ))
  refine test.mul_abs_floorTaylorMarkedWork_le_dissipation hu chart J
    marked hν hr ha hab (hb.trans e.time_mem.2.le) hs
    (show 0 < cost by dsimp only [cost]; positivity) ?_
  intro t ht
  let c := velocityFourierCoeff (fun x => u (x, t))
  have hprefix : t ∈ Icc r e.time := ⟨ha.trans ht.1, ht.2.trans hb⟩
  have ht₀ : t ∈ Ico 0 T := ⟨hr.trans hprefix.1, hprefix.2.trans_lt (e.time_mem.2.trans hs)⟩
  have hchart : t ∈ Icc r s := ⟨hprefix.1, hprefix.2.trans e.time_mem.2.le⟩
  have hχ : Continuous (fun x => chart.cutoff (t, x)) :=
    continuousOn_univ.mp (chart.cutoffContinuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hchart, mem_univ _⟩))
  calc
    _ ≤ C * M ^ 7 * ((scale⁻¹) ^ 2 * min 1 ((2 * |scale⁻¹|) ^ 3)) * V :=
      hsource M hM test.shells (e.cutoff + 3) e.sectionModes test.zeroNotMem test.mask test.maskMeasurable test.maskBound
        test.selector test.selectorMeasurable test.selectorBound c V (Real.sqrt_nonneg _)
        (e.norm_retainedInput_receiver_le hν.le hprefix ht₀)
        scale⁻¹ (chart.center t) (fun x => chart.cutoff (t, x)) hχ (chart.cutoffBound t hchart) (chart.cutoffRadius t hchart)
    _ ≤ C * scale ^ (21 / 5 : ℝ) * ((scale⁻¹) ^ 2 * (2 * |scale⁻¹|) ^ 3) * V := by
      gcongr
      exact min_le_right _ _
    _ = cost := by
      rw [abs_of_pos hR]
      calc
        _ = 8 * C * (scale ^ (21 / 5 : ℝ) * (scale⁻¹) ^ 5 * V) := by ring
        _ = _ := by rw [hscale']; dsimp only [cost]; ring

/-- The marked affine contribution of the actual retained test is bounded
    by physical dissipation with a coefficient independent of the section. -/
theorem exists_recurrentBlockBandExit_markedAffine_decay_bound :
    ∃ C > (0 : ℝ), ∀ {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
      {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
      {seeds : Finset WaveVector}
      (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds),
      0 < ν → 0 ≤ r → s < T → 0 < detector → 1 ≤ max 0 floor → max 0 floor ≤ scale ^ (5 / 9 : ℝ) →
      ∀ {a b : ℝ}, r ≤ a → a ≤ b → b ≤ e.time →
        ν * |e.transition.floorChartMarkedWork hu .affine (max 0 floor) e.taylorChart.center e.taylorChart.cutoff
          e.chartRegistry.packets (floorTaylorQueueMarks e.taylorActive) a b| ≤
          C * Real.sqrt detector * scale ^ (-(7 / 6 : ℝ)) * (dissipationMeasure T ν 0 u (Ioc a b)).toReal := by
  obtain ⟨C, hC, hsource⟩ := exists_norm_floorAffineSourceTest_le_floor_power
  refine ⟨C, hC, ?_⟩
  intro T ν r s scale B floor charge detector testConstant aboveTestConstant u₀ u p hu seeds
    e hν hr hs hdet hM hfloor a b ha hab hb
  let test := e.transition
  let chart := e.taylorChart
  let M := max 0 floor
  let V := Real.sqrt (detector / scale)
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hR : 0 < scale⁻¹ := inv_pos.mpr hscale
  have hpow : M ^ (6 : ℕ) ≤ scale ^ (10 / 3 : ℝ) := by
    refine (pow_le_pow_left₀ (le_max_left 0 floor) hfloor 6).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hscale.le]
    norm_num
  let cost := C * Real.sqrt detector * scale ^ (-(7 / 6 : ℝ))
  refine test.mul_abs_floorChartMarkedWork_le_dissipation hu .affine chart e.chartRegistry.packets
    (floorTaylorQueueMarks e.taylorActive) hν hr ha hab (hb.trans e.time_mem.2.le) hs
    (show 0 < cost by dsimp only [cost]; positivity) ?_
  intro t ht
  have hprefix : t ∈ Icc r e.time := ⟨ha.trans ht.1, ht.2.trans hb⟩
  have ht₀ : t ∈ Ico 0 T := ⟨hr.trans hprefix.1, hprefix.2.trans_lt (e.time_mem.2.trans hs)⟩
  have hchart : t ∈ Icc r s := ⟨hprefix.1, hprefix.2.trans e.time_mem.2.le⟩
  have hχ : Continuous (fun x => chart.cutoff (t, x)) :=
    continuousOn_univ.mp (chart.cutoffContinuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hchart, mem_univ _⟩))
  calc
    _ ≤ C * M ^ 6 * (scale⁻¹) ^ 4 * V :=
      hsource M hM test.shells (e.cutoff + 3) e.sectionModes test.zeroNotMem test.mask test.maskMeasurable test.maskBound
        test.selector test.selectorMeasurable test.selectorBound _ V (Real.sqrt_nonneg _)
        (e.norm_retainedInput_receiver_le hν.le hprefix ht₀) scale⁻¹ hR.le
        (chart.center t) (fun x => chart.cutoff (t, x)) hχ (chart.cutoffBound t hchart) (chart.cutoffRadius t hchart)
    _ ≤ C * scale ^ (10 / 3 : ℝ) * (scale⁻¹) ^ 4 * V := by gcongr
    _ = cost := by
      have hpowR : (scale⁻¹) ^ (4 : ℕ) = scale ^ (-(4 : ℝ)) := by
        rw [← Real.rpow_natCast, Real.inv_rpow hscale.le]
        exact (Real.rpow_neg hscale.le _).symm
      have hinvSqrt : (Real.sqrt scale)⁻¹ = scale ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hscale.le]
      dsimp only [V, cost]
      rw [Real.sqrt_div hdet.le, div_eq_mul_inv (Real.sqrt detector) (Real.sqrt scale), hpowR, hinvSqrt]
      calc
        _ = C * Real.sqrt detector * ((scale ^ (10 / 3 : ℝ) * scale ^ (-(4 : ℝ))) * scale ^ (-(1 / 2 : ℝ))) := by ring
        _ = _ := by rw [← Real.rpow_add hscale, ← Real.rpow_add hscale]; norm_num

/-- Bound the signed low advecting debit of an actual exit by the
    detector cap and the physical dissipation on its prefix. -/
theorem SolvesOn.exists_recurrentBandExit_lowTransport_bound
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) :
    ∃ C ≥ (0 : ℝ), ∀ {r s scale B floor charge detector testConstant aboveTestConstant : ℝ} {seeds : Finset WaveVector}
      (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds),
      0 ≤ r → s < T → 0 ≤ detector →
      let M := max 0 floor
      |e.transition.floorLowFirstTransportWork M u r e.time| ≤
        C * (M * Real.sqrt M) * Real.sqrt (cellEnergy 0 u₀) * Real.sqrt (detector / scale) *
          Real.sqrt ((e.time - r) * (16 * (dissipationMeasure T ν 0 u (Ioc r e.time)).toReal / ν)) := by
  obtain ⟨C, hC, hwork⟩ := hu.exists_floorLowFirstTransportWork_le_dissipation hν
  refine ⟨C, hC, ?_⟩
  intro r s scale B floor charge detector testConstant aboveTestConstant seeds e hr hs hdetector M
  have hcap₀ : 0 ≤ detector / scale := div_nonneg hdetector (zero_le_one.trans e.scale_ge_one)
  exact hwork hr e.time_mem.1.le (e.time_mem.2.trans hs) (le_max_left 0 floor) hcap₀ e.transition
    (fun t ht => e.retainedInput_energy_le hν.le ht ⟨hr.trans ht.1, ht.2.trans_lt (e.time_mem.2.trans hs)⟩)

/-- Small transport and high-input debits force the recorded floor crossing
    of the retained mixed-work test. -/
theorem RecurrentBlockBandExit.floor_residual_crossing_of_small_debits
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hsecond : e.transition.second = false) :
    let M := max 0 floor
    |e.transition.highInputWork hu M r e.time| + |e.transition.floorLowFirstTransportWork M u r e.time| +
      charge / 32 / scale < charge / 8 / scale →
    e.floorResidualRegistry.Crossing e.transition floor (B * scale) e.time (charge / 8 / scale) ((charge / 8 / scale) / 2) := by
  intro M hdebits
  rcases e.floor_residual_route hsecond with hwithin | hcross
  · have herror := (e.floor_route hsecond).1
    change |e.transition.runningWork u r e.time - e.transition.highInputWork hu M r e.time -
      e.transition.floorLowFirstTransportWork M u r e.time -
      e.transition.floorRemainderWork hu M r e.time e.transition.selector| ≤ charge / 32 / scale at herror
    have hcap := hwithin e.time ⟨e.time_mem.1.le, le_rfl⟩
    exfalso
    linarith only [e.transition_charge, (le_abs_self _).trans herror, hdebits, hcap,
      le_abs_self (e.transition.highInputWork hu M r e.time), le_abs_self (e.transition.floorLowFirstTransportWork M u r e.time),
      le_abs_self (e.transition.floorRemainderWork hu M r e.time e.transition.selector),
      show charge / 4 / scale = 2 * (charge / 8 / scale) by ring]
  · exact hcross

/-- The full signed Taylor work of the retained test on a physical subinterval. -/
noncomputable def RecurrentBlockBandExit.floorTaylorWork
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (a b : ℝ) : ℝ :=
  periodicFloorTaylorRunningWork (max 0 floor) e.transition.shells (e.cutoff + 3) e.sectionModes e.transition.zeroNotMem
    e.transition.mask e.transition.maskMeasurable e.transition.maskBound e.transition.selector u
    e.taylorChart.center e.taylorChart.cutoff a b

/-- Exact decomposition of the retained two-low work on any subinterval. -/
theorem RecurrentBlockBandExit.floorLowLowWork_eq_chartWork_add_taylorWork
    {T ν r s scale B floor charge detector testConstant aboveTestConstant a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ max 0 floor)
    (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ e.time) :
    let M := max 0 floor
    let chart := e.taylorChart
    e.transition.floorLowLowWork hu M a b =
      e.transition.floorChartWork .affine M u chart.center chart.cutoff a b +
        e.floorTaylorWork a b + e.transition.floorChartWork .exterior M u chart.center chart.cutoff a b := by
  intro M chart
  let test := e.transition
  have hsub : Icc a s ⊆ Icc r s := Icc_subset_Icc_left ha
  obtain ⟨_, hsplit⟩ := hu.floorLowLow_running_eq_affine_add_taylor_add_exterior hν (hr.trans ha)
    (hab.trans (hb.trans e.time_mem.2.le)) hs M hM test.shells (e.cutoff + 3) e.sectionModes test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound test.selector test.selectorMeasurable test.selectorBound
    chart.center (chart.centerContinuous.mono hsub) chart.cutoff
    (chart.cutoffContinuous.mono fun _ ht => ⟨hsub ht.1, ht.2⟩)
  exact hsplit b ⟨hab, hb.trans e.time_mem.2.le⟩

/-- The affine moments, exterior work, and Taylor work bound the signed
    two-low work on the retained prefix. -/
theorem RecurrentBlockBandExit.floorLowLowWork_le_chartDebits_add_taylorWork
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ max 0 floor)
    {t : ℝ} (ht : t ∈ Icc r e.time) :
    let M := max 0 floor
    let chart := e.taylorChart
    |e.transition.floorLowLowWork hu M r t| ≤
      e.transition.floorTaylorDebits M u chart.center chart.cutoff r t + |e.floorTaylorWork r t| := by
  intro M chart
  let affine := e.transition.floorChartWork .affine M u chart.center chart.cutoff r t
  let exterior := e.transition.floorChartWork .exterior M u chart.center chart.cutoff r t
  have heq : e.transition.floorLowLowWork hu M r t = affine + e.floorTaylorWork r t + exterior :=
    e.floorLowLowWork_eq_chartWork_add_taylorWork hν hr hs hM le_rfl ht.1 ht.2
  have hsum : e.transition.floorLowLowWork hu M r t = (affine + exterior) + e.floorTaylorWork r t := by
    rw [heq]; ring
  change |e.transition.floorLowLowWork hu M r t| ≤ (|affine| + |exterior|) + |e.floorTaylorWork r t|
  rw [hsum]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le affine exterior) le_rfl)

/-- When Taylor work is small, a two-low crossing must use the remaining
    affine and exterior chart budget. The high-residual branch retains its velocity test. -/
theorem RecurrentBlockBandExit.floor_residual_chartDebit_or_velocity
    {T ν r s scale B floor charge detector testConstant aboveTestConstant ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ max 0 floor)
    (hsecond : e.transition.second = false)
    (htaylor : ∀ t ∈ Icc r e.time, scale * |e.floorTaylorWork r t| ≤ ε) :
    let M := max 0 floor
    |e.transition.highInputWork hu M r e.time| + |e.transition.floorLowFirstTransportWork M u r e.time| +
      charge / 32 / scale < charge / 8 / scale →
    ∃ t ∈ Ioo r e.time, |e.transition.floorRemainderWork hu M r t e.transition.selector| = charge / 8 / scale ∧
      (∀ v ∈ Ico r t, |e.transition.floorRemainderWork hu M r v e.transition.selector| < charge / 8 / scale) ∧
      (charge / 16 < scale * e.transition.floorTaylorDebits M u e.taylorChart.center e.taylorChart.cutoff r t + ε ∨
        ∃ second, (charge / 8 / scale) / 4 ≤ |e.transition.floorHighResidualWork hu M r t second| ∧
          OneSidedInputVelocityTest (ownershipRegistryInputLabels e.floorResidualRegistry.packets) u r t
            e.floorResidualRegistry.frontier floor (B * scale)
            (4 * periodicDyadicScale ((e.cutoff + 3 : ℕ) : ℤ)) (M / 4)) := by
  intro M hdebits
  obtain ⟨t, ht, hhit, hfirst, hcharged⟩ := e.floor_residual_crossing_of_small_debits hsecond hdebits
  refine ⟨t, ht, hhit, hfirst, ?_⟩
  rcases hcharged with hlow | hhigh
  · left
    have hscale := zero_lt_one.trans_le e.scale_ge_one
    have ht' : t ∈ Icc r e.time := ⟨ht.1.le, ht.2.le⟩
    have hwork := e.floorLowLowWork_le_chartDebits_add_taylorWork hν hr hs hM ht'
    have hscaled := mul_le_mul_of_nonneg_left hwork hscale.le
    change scale * |e.transition.floorLowLowWork hu M r t| ≤
      scale * (e.transition.floorTaylorDebits M u e.taylorChart.center e.taylorChart.cutoff r t +
        |e.floorTaylorWork r t|) at hscaled
    rw [mul_add] at hscaled
    have hthreshold : scale * ((charge / 8 / scale) / 2) = charge / 16 := by
      field_simp [hscale.ne']
      ring
    have hlow' := mul_lt_mul_of_pos_left hlow hscale
    rw [hthreshold] at hlow'
    linarith only [hlow', hscaled, htaylor t ht']
  · exact Or.inr hhigh

/-- Once the Taylor term is within its allowance, a first floor crossing
    yields either a chart-source record or an outside-band velocity test. -/
theorem RecurrentBlockBandExit.exists_floor_residual_chartSource_or_velocity
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ max 0 floor)
    (hsecond : e.transition.second = false)
    (htaylor : ∀ t ∈ Icc r e.time, scale * |e.floorTaylorWork r t| ≤ charge / 32) :
    let M := max 0 floor
    ∃ registry : RetainedFloorChartRegistry hu r s M scale⁻¹ (charge / 64 / scale) (e.cutoff + 3),
    |e.transition.highInputWork hu M r e.time| + |e.transition.floorLowFirstTransportWork M u r e.time| +
      charge / 32 / scale < charge / 8 / scale →
    ∃ t ∈ Ioo r e.time, |e.transition.floorRemainderWork hu M r t e.transition.selector| = charge / 8 / scale ∧
      (∀ v ∈ Ico r t, |e.transition.floorRemainderWork hu M r v e.transition.selector| < charge / 8 / scale) ∧
      ((∃ part, let work := e.transition.floorChartWork part M u e.taylorChart.center e.taylorChart.cutoff r
        ∃ q ∈ Ioo r t, |work q| = charge / 64 / scale ∧
          (∀ v ∈ Ico r q, |work v| < charge / 64 / scale) ∧
          ∃ P ⊆ ownershipRegistryInputLabels registry.packets, P.Nonempty ∧
            (∀ j ∈ P, (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty) ∧
            (registry.frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ v ∈ Ioo r q, (P, v) ∈ registry.records)) ∨
        ∃ second, (charge / 8 / scale) / 4 ≤ |e.transition.floorHighResidualWork hu M r t second| ∧
          OneSidedInputVelocityTest (ownershipRegistryInputLabels e.floorResidualRegistry.packets) u r t
            e.floorResidualRegistry.frontier floor (B * scale)
            (4 * periodicDyadicScale ((e.cutoff + 3 : ℕ) : ℤ)) (M / 4)) := by
  intro M
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  have hτ : 0 < charge / 64 / scale := div_pos (div_pos e.charge_pos (by norm_num)) hscale
  obtain ⟨registry⟩ := hu.exists_retainedFloorChartRegistry hν hr (e.time_mem.1.trans e.time_mem.2) hs
    (le_max_left 0 floor) (inv_nonneg.mpr hscale.le) hτ (e.cutoff + 3)
  refine ⟨registry, fun hdebits => ?_⟩
  obtain ⟨t, ht, hhit, hfirst, hcharged⟩ :=
    e.floor_residual_chartDebit_or_velocity hν hr hs hM hsecond htaylor hdebits
  refine ⟨t, ht, hhit, hfirst, ?_⟩
  rcases hcharged with htotal | hvelocity
  · left
    let chart := e.taylorChart
    let work (part : FloorChartContribution) := e.transition.floorChartWork part M u chart.center chart.cutoff r
    have hsum : charge / 32 / scale < |work .affine t| + |work .exterior t| := by
      apply (div_lt_iff₀ hscale).mpr
      change charge / 16 < scale * (|work .affine t| + |work .exterior t|) + charge / 32 at htotal
      linarith only [htotal]
    have hpart : ∃ part, charge / 64 / scale < |work part t| := by
      by_cases ha : charge / 64 / scale < |work .affine t|
      · exact ⟨.affine, ha⟩
      · refine ⟨.exterior, ?_⟩
        linarith only [le_of_not_gt ha, hsum, show charge / 32 / scale = 2 * (charge / 64 / scale) by ring]
    obtain ⟨part, hpart⟩ := hpart
    exact ⟨part, registry.first_crossing e.transition part chart.center chart.centerContinuous chart.cutoff
      chart.cutoffContinuous chart.cutoffBound chart.cutoffRadius ⟨ht.1, (ht.2.trans e.time_mem.2).le⟩ hpart⟩
  · exact Or.inr hvelocity

/-- The saturated Taylor tolerance controls the two-low work up to the
    chart debits and the signed contribution of marked pairs. -/
theorem RecurrentBlockBandExit.floorLowLowWork_le_taylor_budget
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ max 0 floor) (hsecond : e.transition.second = false)
    {t : ℝ} (ht : t ∈ Icc r e.time) :
    let M := max 0 floor
    let chart := e.taylorChart
    |e.transition.floorLowLowWork hu M r t| ≤
      e.transition.floorTaylorDebits M u chart.center chart.cutoff r t +
      |e.transition.floorTaylorMarkedWork hu M chart.center chart.cutoff e.taylorRegistry.packets
        (floorTaylorQueueMarks e.taylorActive) r t| + e.taylorTolerance := by
  intro M chart
  let marked := e.transition.floorTaylorMarkedWork hu M chart.center chart.cutoff e.taylorRegistry.packets
    (floorTaylorQueueMarks e.taylorActive) r t
  let unmarked := e.transition.floorTaylorUnmarkedWork (M := M) hu chart e.taylorRegistry.packets
    (floorTaylorQueueMarks e.taylorActive) t
  have hsplit : e.floorTaylorWork r t = marked + unmarked := by
    dsimp only [floorTaylorWork, unmarked, PeriodicRetainedTransitionTest.floorTaylorUnmarkedWork,
      PeriodicRetainedTransitionTest.floorTaylorUnmarkedIntervalWork, marked, chart, M]
    ring
  have hwork := e.floorLowLowWork_le_chartDebits_add_taylorWork hν hr hs hM ht
  rw [hsplit] at hwork
  linarith only [hwork, abs_add_le marked unmarked, e.taylor_route hsecond t ht]

/-- The saturated prefix controls signed Taylor work starting at any
    chart restart in the same retained interval. -/
theorem RecurrentBlockBandExit.floorTaylor_unmarked_subinterval_le
    {T ν r s scale B floor charge detector testConstant aboveTestConstant a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hr : 0 ≤ r) (hs : s < T) (hsecond : e.transition.second = false)
    (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ e.time) :
    |e.transition.floorTaylorUnmarkedIntervalWork (M := max 0 floor) hu e.taylorChart e.taylorRegistry.packets
      (floorTaylorQueueMarks e.taylorActive) a b| ≤ 2 * e.taylorTolerance := by
  rw [e.transition.floorTaylorUnmarkedIntervalWork_eq_prefix_sub hu e.taylorChart e.taylorRegistry.packets
    (floorTaylorQueueMarks e.taylorActive) hr hs ha hab (hb.trans e.time_mem.2.le)]
  have htriangle (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y
  refine (htriangle _ _).trans ?_
  exact (add_le_add (e.taylor_route hsecond b ⟨ha.trans hab, hb⟩)
    (e.taylor_route hsecond a ⟨ha, hab.trans hb⟩)).trans_eq (by ring)

/-- On a restarted subinterval the unmarked chart work is the difference
    of the two prefixes computed with the same receiver and marked pairs. -/
theorem PeriodicRetainedTransitionTest.floorChartUnmarkedWork_eq_prefix_sub
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s M radius a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (part : FloorChartContribution) (chart : FloorTaylorChart r s radius)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex)
    (hr : 0 ≤ r) (hs : s < T) (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) :
    let work := test.floorChartUnmarkedWork hu part M chart.center chart.cutoff J marked
    work a b = work r b - work r a := by
  intro work
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let G (t : ℝ) := periodicFloorChartSourceTest part M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
    test.maskBound test.selector (c t) (chart.center t) (fun x => chart.cutoff (t, x))
  let direct (t : ℝ) := (⟪G t, F t⟫_ℂ).re
  let spent (t : ℝ) := (∑ z ∈ ownershipMarkedInputPairs J marked,
    ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re
  have hF : ContinuousOn F (Icc r s) := (hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr)
  have hG : ContinuousOn G (Icc r s) :=
    continuousOn_periodicFloorChartSourceTest part M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector test.selectorMeasurable test.selectorBound c
      (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr))
      chart.center chart.centerContinuous chart.cutoff chart.cutoffContinuous
  have hd : ContinuousOn direct (Icc r s) := Complex.continuous_re.comp_continuousOn (hG.inner hF)
  have hm : ContinuousOn spent (Icc r s) := by
    apply Complex.continuous_re.comp_continuousOn
    refine continuousOn_finset_sum _ fun z _ => ?_
    let A := innerSL ℂ (physicalSourcePacketAtom z)
    simpa only [physicalSourcePacketAnalysis_apply] using
      ((A.continuous.comp_continuousOn hG).inner (A.continuous.comp_continuousOn hF))
  have hwork (v w : ℝ) (hv : r ≤ v) (hvw : v ≤ w) (hw : w ≤ s) :
      work v w = ∫ t in v..w, (direct t - spent t) := by
    have hsub : Icc v w ⊆ Icc r s := fun _ ht => ⟨hv.trans ht.1, ht.2.trans hw⟩
    rw [intervalIntegral.integral_sub ((hd.mono hsub).intervalIntegrable_of_Icc hvw)
      ((hm.mono hsub).intervalIntegrable_of_Icc hvw)]
    exact congrArg (fun x => x - ∫ t in v..w, spent t)
      (test.floorChartWork_eq_sourceIntegral hu part (hr.trans hv) hvw (hw.trans_lt hs) chart.center chart.cutoff
        (chart.cutoffContinuous.mono (fun _ ht => ⟨hsub ht.1, ht.2⟩)))
  rw [hwork a b ha hab hb, hwork r b le_rfl (ha.trans hab) hb, hwork r a le_rfl ha (hab.trans hb)]
  have hcont := hd.sub hm
  have hleft := (hcont.mono (Icc_subset_Icc_right (hab.trans hb))).intervalIntegrable_of_Icc (μ := volume) ha
  have hsub : Icc a b ⊆ Icc r s := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hright := (hcont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hab
  linarith only [intervalIntegral.integral_add_adjacent_intervals hleft hright]

/-- Each unmarked chart contribution obeys twice the prefix tolerance on
    any retained subinterval. -/
theorem RecurrentBlockBandExit.abs_floorChartUnmarkedWork_le
    {T ν r s scale B floor charge detector testConstant aboveTestConstant a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (part : FloorChartContribution) (hr : 0 ≤ r) (hs : s < T) (hsecond : e.transition.second = false)
    (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ e.time) :
    |e.transition.floorChartUnmarkedWork hu part (max 0 floor) e.taylorChart.center e.taylorChart.cutoff
      e.chartRegistry.packets (floorTaylorQueueMarks e.taylorActive) a b| ≤ 2 * e.taylorTolerance := by
  rw [e.transition.floorChartUnmarkedWork_eq_prefix_sub hu part e.taylorChart e.chartRegistry.packets
    (floorTaylorQueueMarks e.taylorActive) hr hs ha hab (hb.trans e.time_mem.2.le)]
  have htriangle (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y
  exact (htriangle _ _).trans ((add_le_add (e.chart_route hsecond part b ⟨ha.trans hab, hb⟩)
    (e.chart_route hsecond part a ⟨ha, hab.trans hb⟩)).trans_eq (by ring))

/-- Total unmarked work of the three chart contributions on a retained subinterval. -/
theorem RecurrentBlockBandExit.sum_abs_unmarked_floorChartWork_le
    {T ν r s scale B floor charge detector testConstant aboveTestConstant a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hr : 0 ≤ r) (hs : s < T) (hsecond : e.transition.second = false)
    (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ e.time) :
    let marks := floorTaylorQueueMarks e.taylorActive
    let chartWork (part : FloorChartContribution) := e.transition.floorChartUnmarkedWork hu part (max 0 floor)
      e.taylorChart.center e.taylorChart.cutoff e.chartRegistry.packets marks a b
    |e.transition.floorTaylorUnmarkedIntervalWork (M := max 0 floor) hu e.taylorChart e.taylorRegistry.packets marks a b| +
      |chartWork .affine| + |chartWork .exterior| ≤ 3 * (2 * e.taylorTolerance) := by
  exact (add_le_add (add_le_add (e.floorTaylor_unmarked_subinterval_le hr hs hsecond ha hab hb)
    (e.abs_floorChartUnmarkedWork_le .affine hr hs hsecond ha hab hb))
    (e.abs_floorChartUnmarkedWork_le .exterior hr hs hsecond ha hab hb)).trans_eq (by ring)

/-- The actual two-low work differs from the sum of its marked source
    contributions by at most the combined queue tolerance. -/
theorem RecurrentBlockBandExit.abs_floorLowLowWork_sub_marked_le
    {T ν r s scale B floor charge detector testConstant aboveTestConstant a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ max 0 floor) (hsecond : e.transition.second = false)
    (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ e.time) :
    let M := max 0 floor
    let chart := e.taylorChart
    let marks := floorTaylorQueueMarks e.taylorActive
    let chartMarked (part : FloorChartContribution) := e.transition.floorChartMarkedWork hu part M chart.center chart.cutoff
      e.chartRegistry.packets marks a b
    let taylorMarked := e.transition.floorTaylorMarkedWork hu M chart.center chart.cutoff e.taylorRegistry.packets marks a b
    |e.transition.floorLowLowWork hu M a b - (taylorMarked + chartMarked .affine + chartMarked .exterior)| ≤
      3 * (2 * e.taylorTolerance) := by
  intro M chart marks chartMarked taylorMarked
  let taylorWork := e.transition.floorTaylorUnmarkedIntervalWork (M := M) hu chart e.taylorRegistry.packets marks a b
  let chartWork (part : FloorChartContribution) := e.transition.floorChartUnmarkedWork hu part M chart.center chart.cutoff
    e.chartRegistry.packets marks a b
  have hsplit : e.transition.floorLowLowWork hu M a b =
      e.transition.floorChartWork .affine M u chart.center chart.cutoff a b +
        e.floorTaylorWork a b + e.transition.floorChartWork .exterior M u chart.center chart.cutoff a b :=
    e.floorLowLowWork_eq_chartWork_add_taylorWork hν hr hs hM ha hab hb
  have heq : e.transition.floorLowLowWork hu M a b - (taylorMarked + chartMarked .affine + chartMarked .exterior) =
      taylorWork + chartWork .affine + chartWork .exterior := by
    rw [hsplit]
    dsimp only [chartMarked, taylorMarked, taylorWork, chartWork, PeriodicRetainedTransitionTest.floorChartUnmarkedWork,
      PeriodicRetainedTransitionTest.floorTaylorUnmarkedIntervalWork, floorTaylorWork, M, chart]
    ring
  rw [heq]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  exact e.sum_abs_unmarked_floorChartWork_le hr hs hsecond ha hab hb

/-- Full signed Taylor work differs from the marked contribution by at
    most twice the tolerance on a retained subinterval. -/
theorem RecurrentBlockBandExit.abs_floorTaylorWork_le_marked_add_tolerance
    {T ν r s scale B floor charge detector testConstant aboveTestConstant a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hr : 0 ≤ r) (hs : s < T) (hsecond : e.transition.second = false)
    (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ e.time) :
    |e.floorTaylorWork a b| ≤ 2 * e.taylorTolerance +
      |e.transition.floorTaylorMarkedWork hu (max 0 floor) e.taylorChart.center e.taylorChart.cutoff
        e.taylorRegistry.packets (floorTaylorQueueMarks e.taylorActive) a b| := by
  let marked := e.transition.floorTaylorMarkedWork hu (max 0 floor) e.taylorChart.center e.taylorChart.cutoff
    e.taylorRegistry.packets (floorTaylorQueueMarks e.taylorActive) a b
  let unmarked := e.transition.floorTaylorUnmarkedIntervalWork (M := max 0 floor) hu e.taylorChart
    e.taylorRegistry.packets (floorTaylorQueueMarks e.taylorActive) a b
  have hsplit : e.floorTaylorWork a b = unmarked + marked := by
    dsimp only [floorTaylorWork, unmarked, PeriodicRetainedTransitionTest.floorTaylorUnmarkedIntervalWork, marked]
    ring
  rw [hsplit]
  exact (abs_add_le unmarked marked).trans
    (add_le_add (e.floorTaylor_unmarked_subinterval_le hr hs hsecond ha hab hb) le_rfl)

/-- On every subinterval the marked part of the Taylor work spends physical
    dissipation. The full Taylor work also includes the unmarked tolerance. -/
theorem RecurrentBlockBandExit.exists_floorTaylorWork_dissipation_bound
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 < ν) (hr : 0 ≤ r) (hs : s < T) :
    ∃ C > (0 : ℝ), ∀ {a b : ℝ}, r ≤ a → a ≤ b → b ≤ e.time →
      let payment := C * (scale⁻¹) ^ 5 * (dissipationMeasure T ν 0 u (Ioc a b)).toReal
      ν * |e.transition.floorTaylorMarkedWork hu (max 0 floor) e.taylorChart.center e.taylorChart.cutoff
        e.taylorRegistry.packets (floorTaylorQueueMarks e.taylorActive) a b| ≤ payment ∧
      (e.transition.second = false → ν * |e.floorTaylorWork a b| ≤ ν * (2 * e.taylorTolerance) + payment) := by
  obtain ⟨C, hC, hbudget⟩ := hu.exists_retainedTransition_floorTaylor_markedWork_dissipation_bound hν
    (le_max_left 0 floor) (e.cutoff + 3)
  refine ⟨C, hC, ?_⟩
  intro a b ha hab hb payment
  let marked := e.transition.floorTaylorMarkedWork hu (max 0 floor) e.taylorChart.center e.taylorChart.cutoff
    e.taylorRegistry.packets (floorTaylorQueueMarks e.taylorActive) a b
  have hmarked : ν * |marked| ≤ payment := hbudget hr ha hab (hb.trans e.time_mem.2.le) hs
    (inv_pos.mpr (zero_lt_one.trans_le e.scale_ge_one)) e.transition e.taylorChart e.taylorRegistry.packets
    (floorTaylorQueueMarks e.taylorActive)
  refine ⟨hmarked, fun hsecond => ?_⟩
  calc
    _ ≤ ν * (2 * e.taylorTolerance + |marked|) :=
      mul_le_mul_of_nonneg_left (e.abs_floorTaylorWork_le_marked_add_tolerance hr hs hsecond ha hab hb) hν.le
    _ = ν * (2 * e.taylorTolerance) + ν * |marked| := mul_add _ _ _
    _ ≤ _ := add_le_add le_rfl hmarked

/-- After saturation the two-low work is bounded by the chart debits,
    the Taylor tolerance and physical dissipation on the tested prefix. -/
theorem RecurrentBlockBandExit.exists_floorLowLowWork_dissipation_bound
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 < ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ max 0 floor)
    (hsecond : e.transition.second = false) :
    ∃ C > (0 : ℝ), ∀ t ∈ Icc r e.time,
      let M := max 0 floor
      let chart := e.taylorChart
      ν * |e.transition.floorLowLowWork hu M r t| ≤
        ν * (e.transition.floorTaylorDebits M u chart.center chart.cutoff r t + e.taylorTolerance) +
          C * (scale⁻¹) ^ 5 * (dissipationMeasure T ν 0 u (Ioc r t)).toReal := by
  obtain ⟨C, hC, hbudget⟩ := e.exists_floorTaylorWork_dissipation_bound hν hr hs
  refine ⟨C, hC, fun t ht => ?_⟩
  have htotal := mul_le_mul_of_nonneg_left (e.floorLowLowWork_le_taylor_budget hν.le hr hs hM hsecond ht) hν.le
  have hmarked := (hbudget le_rfl ht.1 ht.2).1
  rw [mul_add, mul_add] at htotal
  linarith only [htotal, hmarked, mul_add ν
    (e.transition.floorTaylorDebits (max 0 floor) u e.taylorChart.center e.taylorChart.cutoff r t)
    e.taylorTolerance]

/-- Any first-placement terminal charge beyond the high-input, transport,
    chart and Taylor allowances is paid on its actual physical prefix. -/
theorem RecurrentBlockBandExit.exists_terminalWork_taylor_dissipation_bound
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 < ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ max 0 floor)
    (hsecond : e.transition.second = false) :
    ∃ C > (0 : ℝ),
      let M := max 0 floor
      let debits := |e.transition.highInputWork hu M r e.time| + |e.transition.floorTransportResidualWork M u r e.time| +
        e.transition.floorTaylorDebits M u e.taylorChart.center e.taylorChart.cutoff r e.time + e.taylorTolerance
      ν * (charge / 4 / scale - debits) ≤
        C * (scale⁻¹) ^ 5 * (dissipationMeasure T ν 0 u (Ioc r e.time)).toReal := by
  obtain ⟨C, hC, hbound⟩ := e.exists_floorLowLowWork_dissipation_bound hν hr hs hM hsecond
  refine ⟨C, hC, ?_⟩
  intro M debits
  let high := e.transition.highInputWork hu M r e.time
  let transport := e.transition.floorTransportResidualWork M u r e.time
  let low := e.transition.floorLowLowWork hu M r e.time
  have hsplit := hu.retainedTransitionWork_eq_high_add_floor_terms hr e.time_mem.1.le (e.time_mem.2.trans hs)
    (fun k hk => max_le (periodicDyadicScale_pos k).le ((e.shell_range k).mp hk).2.1) e.transition
  simp only [hsecond, Bool.false_eq_true, if_false] at hsplit
  have htotal : charge / 4 / scale ≤ |high| + |transport| + |low| := by
    have hcharge := e.transition_charge
    change e.transition.runningWork u r e.time = high + transport + low at hsplit
    linarith only [hcharge, hsplit, le_abs_self high, le_abs_self transport, le_abs_self low]
  have hlow := hbound e.time ⟨e.time_mem.1.le, le_rfl⟩
  dsimp only [debits]
  linarith only [mul_le_mul_of_nonneg_left htotal hν.le, hlow]

/-- The frame used by the saturated Taylor test stays elliptic on the
    retained prefix or reaches its first frontier with a dissipation payment. -/
theorem RecurrentBlockBandExit.taylorFrame_elliptic_or_payment
    {T ν r s scale B floor charge detector testConstant aboveTestConstant ellipticity : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 < ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ max 0 floor) (hE : 1 < ellipticity) :
    (∀ t ∈ Icc r e.time, affineFrameEllipticity (e.taylorFrame t) < ellipticity) ∨
      ∃ q ∈ Ioc r e.time, affineFrameEllipticity (e.taylorFrame q) = ellipticity ∧
        (∀ t ∈ Ico r q, affineFrameEllipticity (e.taylorFrame t) < ellipticity) ∧
        ν * (1 - ellipticity⁻¹) ^ 2 ≤ 9 * ((annularCutoffModes (max 0 floor)).card : ℝ) * ellipticity ^ 2 *
          (q - r) * (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
  by_cases hell : ∀ t ∈ Icc r e.time, affineFrameEllipticity (e.taylorFrame t) < ellipticity
  · exact Or.inl hell
  obtain ⟨stop, hstop⟩ := not_forall.mp hell
  obtain ⟨ht, hlarge⟩ := Classical.not_imp.mp hstop
  let clock := physicalTime (↑(1 : ℝˣ)) 0
  have hclock_id (t : ℝ) : clock t = t := by simp [clock, physicalTime]
  have hsub : Icc r stop ⊆ Icc r s := Icc_subset_Icc_right (ht.2.trans e.time_mem.2.le)
  have hclock : MapsTo clock (Icc r stop) (Ico 0 T) := by
    intro t ht
    rw [hclock_id]
    exact ⟨hr.trans ht.1, (hsub ht).2.trans_lt hs⟩
  have hframe (t : ℝ) (ht : t ∈ Icc r stop) := (e.taylor_chart_eq.mono hsub t ht).2
  obtain ⟨q, hq, hhit, hfirst, hpay⟩ := hu.exists_first_periodicLowFrequency_affineFrame_payment
    hν hM ht.1 hE (1 : ℝˣ) 0 e.taylorChart.center e.taylorFrame hclock
    (e.taylorChart.centerContinuous.mono hsub) e.taylor_frame_eq
    (fun t ht => by simpa [physicalTime] using hframe t ht) (le_of_not_gt hlarge)
  exact Or.inr ⟨q, ⟨hq.1, hq.2.trans ht.2⟩, hhit, hfirst, by simpa [physicalTime] using hpay⟩

/-- A small physical tail excludes every first ellipticity payment on the
    short windows of the actual recurrent chart. -/
theorem RecurrentBlockBandExit.taylorFrame_short_restarts_elliptic
    {T ν r s scale B floor charge detector testConstant aboveTestConstant ellipticity window : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 < ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ max 0 floor) (hcut : (max 0 floor) ^ 3 ≤ scale ^ 2)
    (hE : 1 < ellipticity) (hW : 0 < window)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < affineFramePayment ν ellipticity window)
    {a b : ℝ} (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ e.time) (hshort : scale ^ 2 * (b - a) ≤ window) :
    ∀ t ∈ Icc a b, affineFrameEllipticity ((e.taylorFrame a).symm.trans (e.taylorFrame t)) < ellipticity := by
  let root : ℝˣ := Units.mk0 scale (zero_lt_one.trans_le e.scale_ge_one).ne'
  have hsub : Icc a b ⊆ Icc r s := fun _ ht => ⟨ha.trans ht.1, ht.2.trans (hb.trans e.time_mem.2.le)⟩
  have hbT : b < T := hb.trans_lt (e.time_mem.2.trans hs)
  rcases hu.restarted_periodicLowFrequencyChart_elliptic_or_paid hν (hr.trans ha) hab hbT hM hE hW
    root e.scale_ge_one hcut hshort 0 e.taylorChart.center e.taylorFrame
    (e.taylor_chart_eq.mono hsub) (fun t ht => e.taylor_frame_det t (hsub ht)) with hsafe | hpaid
  · exact hsafe
  · obtain ⟨_, _, w, hleft, _, _, _, _, hpay⟩ := hpaid
    let μ := dissipationMeasure T ν 0 u
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
    have howned : Ioc w.left w.right ⊆ Ioo r T :=
      fun t ht => ⟨(ha.trans_eq hleft.symm).trans_lt ht.1, ht.2.trans_lt w.rightLtTerminal⟩
    have hsmall := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono howned)).trans_lt htail
    exact (hsmall.not_ge hpay).elim

/-- A finite cover by successive short windows of the retained prefix,
    with the frame reset at each left endpoint. -/
def RecurrentBlockBandExit.ShortTaylorPartition
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (ellipticity window : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ N > (0 : ℕ), ∃ time : ℕ → ℝ, time 0 = r ∧ time N = e.time ∧
    (∀ t ∈ Icc r e.time, ∃ j < N, t ∈ Icc (time j) (time (j + 1))) ∧
    ∀ j < N, r ≤ time j ∧ time j < time (j + 1) ∧ time (j + 1) ≤ e.time ∧
      scale ^ 2 * (time (j + 1) - time j) ≤ window ∧
      (e.transition.second = false → ∀ t ∈ Icc (time j) (time (j + 1)),
        |e.transition.floorTaylorUnmarkedIntervalWork (M := max 0 floor) hu e.taylorChart e.taylorRegistry.packets
          (floorTaylorQueueMarks e.taylorActive) (time j) t| ≤ 2 * e.taylorTolerance ∧
        ν * |e.floorTaylorWork (time j) t| ≤ ν * (2 * e.taylorTolerance) +
          C * (scale⁻¹) ^ 5 * (dissipationMeasure T ν 0 u (Ioc (time j) t)).toReal) ∧
      let root : ℝˣ := Units.mk0 scale (zero_lt_one.trans_le e.scale_ge_one).ne'
      let clock := physicalTime root (time j)
      let duration := scale ^ 2 * (time (j + 1) - time j)
      let center := e.taylorChart.center ∘ clock
      let F (t : ℝ) := (e.taylorFrame (time j)).symm.trans (e.taylorFrame (clock t))
      F 0 = ContinuousLinearEquiv.refl ℝ Space ∧
      SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity (max 0 floor) (fun x => u (x, clock t)))
        (scale⁻¹ ^ 2) center F (Icc 0 duration) ∧
      ∀ t ∈ Icc 0 duration, (spatialFrameMatrix (F t).toContinuousLinearMap).det = 1 ∧
        affineFrameEllipticity (F t) < ellipticity ∧
        ∀ y : Space, HasDerivWithinAt
          (fun q => affineOneForm clock center (parabolicFrame (fun _ => root) F) u (y, q))
          (periodicLowFrequencyChartMomentum ν (max 0 floor) (time j) root center F u p (y, t)) (Icc 0 duration) t

theorem RecurrentBlockBandExit.shortTaylorPartition_of_small_tail
    {T ν r s scale B floor charge detector testConstant aboveTestConstant ellipticity window : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 < ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ max 0 floor) (hcut : (max 0 floor) ^ 3 ≤ scale ^ 2)
    (hE : 1 < ellipticity) (hW : 0 < window)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < affineFramePayment ν ellipticity window) :
    e.ShortTaylorPartition ellipticity window := by
  obtain ⟨C, hC, hbudget⟩ := e.exists_floorTaylorWork_dissipation_bound hν hr hs
  let normalizedLength := scale ^ 2 * (e.time - r)
  let N := max 1 ⌈normalizedLength / window⌉₊
  have hN : 0 < N := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlarge : normalizedLength / window ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈normalizedLength / window⌉₊)
  let width := (e.time - r) / (N : ℝ)
  have hwidth : 0 < width := div_pos (sub_pos.mpr e.time_mem.1) hN'
  have hwidth' : scale ^ 2 * width ≤ window := by
    rw [show scale ^ 2 * width = normalizedLength / (N : ℝ) by dsimp only [width, normalizedLength]; rw [mul_div_assoc]]
    exact (div_le_iff₀ hN').mpr (((div_le_iff₀ hW).mp hlarge).trans_eq (mul_comm _ _))
  let time (j : ℕ) := r + (j : ℝ) * width
  have htime₀ : time 0 = r := by simp [time]
  have htimeN : time N = e.time := by
    dsimp only [time, width]
    field_simp [hN'.ne']
    ring
  have htime : StrictMono time := by
    intro i j hij
    have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right hcast hwidth)
  refine ⟨C, hC, N, hN, time, htime₀, htimeN, ?_, ?_⟩
  · intro t ht
    have hexists : ∃ j, t ≤ time j := ⟨N, ht.2.trans_eq htimeN.symm⟩
    have hle := Nat.find_min' hexists (ht.2.trans_eq htimeN.symm)
    have hhit := Nat.find_spec hexists
    cases hc : Nat.find hexists with
    | zero =>
      rw [hc] at hhit
      exact ⟨0, hN, htime₀.symm ▸ ht.1, hhit.trans (htime.monotone (Nat.zero_le 1))⟩
    | succ j =>
      have hbefore : j < Nat.find hexists := by rw [hc]; exact Nat.lt_succ_self j
      rw [hc] at hhit hle
      exact ⟨j, Nat.lt_of_succ_le hle, (lt_of_not_ge (Nat.find_min hexists hbefore)).le, hhit⟩
  · intro j hj
    have hra : r ≤ time j := htime₀ ▸ htime.monotone (Nat.zero_le j)
    have hab : time j < time (j + 1) := htime (Nat.lt_succ_self j)
    have hbt : time (j + 1) ≤ e.time := (htime.monotone (Nat.succ_le_of_lt hj)).trans_eq htimeN
    have hshort : scale ^ 2 * (time (j + 1) - time j) ≤ window := by
      convert hwidth' using 1
      dsimp only [time]
      push_cast
      ring
    refine ⟨hra, hab, hbt, hshort, fun hsecond t ht =>
      ⟨e.floorTaylor_unmarked_subinterval_le hr hs hsecond hra ht.1 (ht.2.trans hbt),
        (hbudget hra ht.1 (ht.2.trans hbt)).2 hsecond⟩, ?_⟩
    let root : ℝˣ := Units.mk0 scale (zero_lt_one.trans_le e.scale_ge_one).ne'
    intro chartScale clock duration center F
    have hsub : Icc (time j) (time (j + 1)) ⊆ Icc r s :=
      fun _ ht => ⟨hra.trans ht.1, ht.2.trans (hbt.trans e.time_mem.2.le)⟩
    have hell := e.taylorFrame_short_restarts_elliptic hν hr hs hM hcut hE hW htail hra hab.le hbt hshort
    obtain ⟨hmap, hinit, hflow, hmomentum⟩ := hu.restarted_periodicLowFrequencyChart_on_window
      (hr.trans hra) hab.le (hbt.trans_lt (e.time_mem.2.trans hs)) root e.taylorChart.center e.taylorFrame
      (e.taylor_chart_eq.mono hsub) (fun t ht => e.taylor_frame_det t (hsub ht))
    exact ⟨hinit, hflow, fun t ht => ⟨(hmomentum t ht).1, hell (clock t) (hmap ht), (hmomentum t ht).2⟩⟩

set_option maxHeartbeats 2400000 in
/-- The two-low branch of a retained floor crossing feeds the Taylor registry
    on the same test, with the chart and the marked debit chosen after the registry. -/
theorem RecurrentBlockBandExit.exists_floorTaylor_registry_of_small_debits
    {T ν r s scale B floor charge detector testConstant aboveTestConstant radius τ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ max 0 floor) (hτ : 0 < τ)
    (hsecond : e.transition.second = false) :
    let M := max 0 floor
    |e.transition.highInputWork hu M r e.time| + |e.transition.floorLowFirstTransportWork M u r e.time| +
      charge / 32 / scale < charge / 8 / scale →
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Finset FloorTaylorEvent, records.card ≤ 2 ^ labels.card ∧
      (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
        ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
      ∀ (chart : FloorTaylorChart r s radius) (marked : Finset OwnershipInputPacketIndex),
        let spent := e.transition.floorTaylorMarkedWork hu M chart.center chart.cutoff J marked r
        let run (q : ℝ) := periodicFloorTaylorRunningWork M e.transition.shells (e.cutoff + 3) e.sectionModes
          e.transition.zeroNotMem e.transition.mask e.transition.maskMeasurable e.transition.maskBound
          e.transition.selector u chart.center chart.cutoff r q - spent q
        (∀ t ∈ Ioo r e.time, |e.transition.floorRemainderWork hu M r t e.transition.selector| = charge / 8 / scale →
          τ + e.transition.floorTaylorDebits M u chart.center chart.cutoff r t + |spent t| ≤ (charge / 8 / scale) / 2) →
        ∃ t ∈ Ioo r e.time, |e.transition.floorRemainderWork hu M r t e.transition.selector| = charge / 8 / scale ∧
          (∀ v ∈ Ico r t, |e.transition.floorRemainderWork hu M r v e.transition.selector| < charge / 8 / scale) ∧
          ((∃ second, (charge / 8 / scale) / 4 ≤ |e.transition.floorHighResidualWork hu M r t second| ∧
              OneSidedInputVelocityTest (ownershipRegistryInputLabels e.floorResidualRegistry.packets) u r t
                e.floorResidualRegistry.frontier floor (B * scale) (4 * periodicDyadicScale ((e.cutoff + 3 : ℕ) : ℤ)) (M / 4)) ∨
            ∃ q ∈ Ioo r t, |run q| = τ ∧ (∀ v ∈ Ico r q, |run v| < τ) ∧
              ∃ P ⊆ labels, P.Nonempty ∧ (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty) ∧
                (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ v ∈ Ioo r q, (P, v) ∈ records)) := by
  intro M hdebits
  obtain ⟨frontier, hfrontier, J, records, hcard, hrecords, hregistry⟩ :=
    hu.exists_retainedTransition_floorTaylor_unmarked_registry (radius := radius) hν hr
      (e.time_mem.1.trans e.time_mem.2) hs hτ hM (e.cutoff + 3)
  obtain ⟨t, ht, hhit, hfirst, hcharged⟩ := e.floor_residual_crossing_of_small_debits hsecond hdebits
  refine ⟨frontier, hfrontier, J, records, hcard, hrecords, ?_⟩
  intro chart marked spent run hbudget
  refine ⟨t, ht, hhit, hfirst, ?_⟩
  rcases hcharged with hlow | hhigh
  · exact Or.inr (hregistry e.transition chart.center chart.centerContinuous chart.cutoff chart.cutoffContinuous
      chart.cutoffCompact chart.cutoffBound chart.cutoffRadius marked ⟨ht.1, (ht.2.trans e.time_mem.2).le⟩
      le_rfl ((hbudget t ht hhit).trans_lt hlow))
  · exact Or.inl hhigh

/-- If the low-frequency contribution fits its budget, the retained exit
    gives a first crossing above the floor or a floor-remainder crossing. -/
theorem SolvesOn.exists_recurrentBandExit_work_crossing
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ),
    ∀ {r s scale B floor charge detector testConstant aboveTestConstant : ℝ} {seeds : Finset WaveVector}
      (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds),
      0 ≤ r → s < T → 0 ≤ detector →
      let M := max 0 floor
      let lowFirst := C₁ * (M * Real.sqrt M) * Real.sqrt (cellEnergy 0 u₀) * Real.sqrt (detector / scale) *
        Real.sqrt ((e.time - r) * (16 * (dissipationMeasure T ν 0 u (Ioc r e.time)).toReal / ν))
      let lowSecond := C₂ * (M ^ 2 * Real.sqrt M) * Real.sqrt (cellEnergy 0 u₀) * (detector / scale) * (e.time - r)
      (if e.transition.second then lowSecond < charge / 8 / scale else lowFirst < charge / 32 / scale) →
      e.transition.AboveFloorCrossing hu M r e.time (charge / 16 / scale) e.aboveFloorRegistry.bound
        e.aboveFloorRegistry.frontier e.aboveFloorRegistry.input_gap e.aboveFloorRegistry.packets e.aboveFloorRegistry.records ∨
      e.transition.FloorRemainderCrossing hu M ((charge / 8 / scale) / 2) r e.time
        (charge / 8 / scale) e.floorFrontier e.floorLabels e.floorRecords ∧
      e.floorResidualRegistry.Crossing e.transition floor (B * scale) e.time (charge / 8 / scale) ((charge / 8 / scale) / 2) := by
  obtain ⟨C₁, hC₁, hlowFirst⟩ := hu.exists_recurrentBandExit_lowTransport_bound hν
  obtain ⟨C₂, hC₂, hlowSecond⟩ := hu.exists_floorLowSecondWork_le_energyCap hν.le
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  intro r s scale B floor charge detector testConstant aboveTestConstant seeds e hr hs hdetector M lowFirst lowSecond hsmall
  have hq : e.time ∈ Ioc r s := ⟨e.time_mem.1, e.time_mem.2.le⟩
  by_cases hhigh : charge / 16 / scale < |e.transition.highInputWork hu M r e.time|
  · exact Or.inl (e.aboveFloorRegistry.first_crossing e.transition hq hhigh)
  have hhigh := le_of_not_gt hhigh
  cases hsecond : e.transition.second
  · simp only [hsecond, Bool.false_eq_true, if_false] at hsmall
    have htransport := (hlowFirst e hr hs hdetector).trans_lt hsmall
    have hdebits : |e.transition.highInputWork hu M r e.time| + |e.transition.floorLowFirstTransportWork M u r e.time| +
        charge / 32 / scale < charge / 8 / scale := by
      linarith only [htransport, hhigh, show charge / 16 / scale + 2 * (charge / 32 / scale) = charge / 8 / scale by ring]
    exact Or.inr ⟨(e.floor_route hsecond).2 hdebits, e.floor_residual_crossing_of_small_debits hsecond hdebits⟩
  · simp only [hsecond, if_true] at hsmall
    have hqT := e.time_mem.2.trans hs
    have hM (k : ℤ) (hk : k ∈ e.shells) : M ≤ periodicDyadicScale k :=
      max_le (periodicDyadicScale_pos k).le ((e.shell_range k).mp hk).2.1
    have hwork := hu.retainedTransitionWork_eq_high_add_floor_terms hr hq.1.le hqT hM e.transition
    simp only [hsecond, if_true, add_zero] at hwork
    have htransport := hlowSecond hr hq.1.le hqT (le_max_left 0 floor) e.transition hsecond hM
      (fun t ht => e.retainedInput_energy_le hν.le ht ⟨hr.trans ht.1, ht.2.trans_lt hqT⟩)
    have htransport : |e.transition.floorTransportResidualWork M u r e.time| < charge / 8 / scale :=
      htransport.trans_lt hsmall
    have hcharge₀ : 0 < charge / 16 / scale := div_pos (div_pos e.charge_pos (by norm_num))
      (zero_lt_one.trans_le e.scale_ge_one)
    exfalso
    linarith only [e.transition_charge, hwork, (le_abs_self _).trans hhigh, (le_abs_self _).trans_lt htransport,
      hcharge₀, show charge / 4 / scale = 4 * (charge / 16 / scale) by ring,
      show charge / 8 / scale = 2 * (charge / 16 / scale) by ring]

private theorem annularCutoffModes_max_one (M : ℝ) : annularCutoffModes (max 1 M) = annularCutoffModes M := by
  ext n
  simp only [mem_annularCutoffModes, le_max_iff]
  refine ⟨fun ⟨hn, hb⟩ => ⟨hn, ?_⟩, fun ⟨hn, hnM⟩ => ⟨hn, Or.inr hnM⟩⟩
  rcases hb with hn₁ | hnM
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    have hi₁ : (1 : ℤ) ≤ |n i| := by
      have hpos := abs_pos.mpr hi
      omega
    have hmag : (1 : ℝ) ≤ Real.sqrt (waveLengthSq n) :=
      (by exact_mod_cast hi₁ : (1 : ℝ) ≤ |(n i : ℝ)|).trans (wave_coordinate_le n i)
    have hπ : (1 : ℝ) < 2 * Real.pi := by linarith only [Real.pi_gt_three]
    have hfreq : 2 * Real.pi ≤ frequencyMagnitude n := by
      simpa only [frequencyMagnitude, mul_one] using mul_le_mul_of_nonneg_left hmag (by positivity : 0 ≤ 2 * Real.pi)
    exact (hπ.not_ge (hfreq.trans hn₁)).elim
  · exact hnM

/-- The heat adjoint of the recovered velocity test gives a charged
    packet bundle and a physical dissipation bound on its own window. -/
def SolvesOn.HasTransportHeatPackets
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (D : Finset WaveVector) (v : WaveVector → ComplexVelocity) (α R A b t : ℝ) : Prop :=
  let cap := max 1 (Real.sqrt (cellEnergy 0 u₀))
  let len := ownershipHeatWindowLength ν α A cap
  let a := ownershipHeatWindowStart ν α A cap 1 b t
  let calibration := 2 * Real.sqrt len * Real.sqrt (360 * R)
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
  let z (q : ℝ) (k : WaveVector) := heatFactor ν (t - q) k • v k
  b ≤ a ∧ a < t ∧ t - a ≤ len ∧
    A / 2 ≤ ‖∫ q in Ioc a t, periodicBandPairing D (z q) (fullProjectedConvection (c q) (c q))‖ ∧
    ν * (A / 2) / Real.sqrt (360 * R) ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal ∧
    ∃ G : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure a t),
      ‖G‖ = calibration ∧ IntegrableOn (fun q => ⟪G q, F q⟫_ℂ) (Ioc a t) ∧
      A ≤ ‖∫ q in Ioc a t, ⟪G q, F q⟫_ℂ‖ ∧
      ∃ Q : Finset OwnershipInteractionPacketIndex, A ^ 2 / 2 ≤
        ∑ j ∈ Q, ‖∫ q in Ioc a t,
          ⟪((calibration : ℂ) • ownershipInteractionPacketAtom (r := a) (s := t) j) q, F q⟫_ℂ‖ ^ 2

set_option maxHeartbeats 2300000 in
/-- A unit annular detector with a small inherited heat pairing yields
    both a dissipation charge and a finite source-packet bundle. -/
theorem SolvesOn.hasTransportHeatPackets_of_small_reset_pairing
    {T ν b t A α R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hb₀ : 0 ≤ b) (hbt : b < t) (ht : t < T)
    (hA : 0 < A) (hα : 0 < α) (hR : 0 < R)
    (D : Finset WaveVector) (hlo : ∀ k ∈ D, α ≤ frequencyMagnitude k) (hhi : ∀ k ∈ D, frequencyMagnitude k ≤ R)
    (v : WaveVector → ComplexVelocity) (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hunit : (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1)
    (hsmall : ‖periodicBandPairing D (fun k => heatFactor ν (t - b) k • v k)
      (velocityFourierCoeff (fun x => u (x, b)))‖ ≤ A / 2)
    (hterm : A ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))).re) :
    hu.HasTransportHeatPackets D v α R A b t := by
  let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
  let cap := max 1 (Real.sqrt (cellEnergy 0 u₀))
  have hcap₀ : 0 < cap := zero_lt_one.trans_le (le_max_left _ _)
  have hcap (q : ℝ) (hq : q ∈ Icc b t) : 1 ^ 2 * (Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) *
      Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖c q k i‖ ^ 2)) ≤ cap := by
    rw [hunit, Real.sqrt_one, one_pow, one_mul, one_mul]
    have hqreg : q ∈ Ico 0 T := ⟨hb₀.trans hq.1, hq.2.trans_lt ht⟩
    have hreg := hu.smoothPeriodicSolenoidal_slice hqreg
    have hsum := velocityModeEnergy_hasSum hreg.1.continuous hreg.2.1 0
    have henergy := (hsum.summable.sum_le_tsum D (fun k _ => velocityModeEnergy_nonneg _ k)).trans
      (hsum.tsum_eq.trans_le (cellEnergy_le_initial hu hν.le hqreg 0))
    exact (Real.sqrt_le_sqrt henergy).trans (le_max_right _ _)
  have hprofile : (1 : ℝ) ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ 1 ^ 2 := by
    rw [one_pow, one_mul, one_pow, ← hunit]
    apply Finset.sum_le_sum
    intro k _
    let E := ∑ i : Fin 3, ‖v k i‖ ^ 2
    have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm : ‖v k‖ ≤ Real.sqrt E := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg ‖v k j‖) (Finset.mem_univ i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hE)
  have hterm' : A ≤ 1 ^ 2 * ‖periodicBandPairing D v (c t)‖ := by
    simpa only [one_pow, one_mul] using hterm.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hlo' : ∀ k ∈ D, α * 1 ≤ frequencyMagnitude k := by simpa only [mul_one] using hlo
  have hhi' : ∀ k ∈ D, frequencyMagnitude k ≤ R * 1 := by simpa only [mul_one] using hhi
  have hD₀ : 0 ∉ D := by
    intro h
    have hz := hlo 0 h
    simp [frequencyMagnitude] at hz
    exact hα.not_ge hz
  let len := ownershipHeatWindowLength ν α A cap
  let a := ownershipHeatWindowStart ν α A cap 1 b t
  let calibration := 2 * Real.sqrt len * Real.sqrt (360 * R)
  have hlen : 0 < len := ownershipHeatWindowLength_pos hν hα
  have hcal : 0 < calibration := by dsimp only [calibration]; positivity
  obtain ⟨hba, hat, hwidth⟩ := ownershipHeatWindowStart_bounds (A := A) (M := cap) hν hα zero_lt_one hbt
  have hsmall' : 1 ^ 2 * ‖periodicBandPairing D (fun k => heatFactor ν (t - b) k • v k) (c b)‖ ≤ A / 2 := by
    simpa only [one_pow, one_mul] using hsmall
  have hphys := hu.annular_heat_window_convection_charge hν hα zero_lt_one hb₀ hbt ht hA hcap₀ D v
    hlo' hcap hsmall' hterm'
  have hpay := hu.root_payment_of_annular_heat_window_convection_charge hν hmean zero_lt_one
    (hb₀.trans hba) hat.le ht hR zero_lt_one 0 D hD₀ v hhi' hsol hprofile hphys
  have hwindow : t - a ≤ len := by
    simpa [normalizedTime, a, len] using hwidth
  refine ⟨hba, hat, hwindow, by simpa only [one_pow, one_mul] using hphys, ?_, ?_⟩
  · simpa only [one_pow, mul_one, inv_one] using hpay
  have hpackets := hu.annular_heat_window_reset_or_charged_bundle (C := calibration * Real.sqrt ν)
    hν hmean hα zero_lt_one hb₀ hbt ht hA hcap₀ hR zero_lt_one (by positivity) D v hlo' hhi' hsol hprofile hcap hterm'
  rcases hpackets with hbad | hpackets
  · exact (hbad.not_ge hsmall').elim
  · have hnorm : calibration * Real.sqrt ν / Real.sqrt ν = calibration :=
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hν).ne'
    have hmass : calibration * (A / 2) /
        (Real.sqrt (ownershipHeatWindowLength ν α A cap) * Real.sqrt (360 * R)) = A := by
      change calibration * (A / 2) / (Real.sqrt len * Real.sqrt (360 * R)) = A
      dsimp only [calibration]
      field_simp
    simpa only [hnorm, one_pow, mul_one, hmass] using hpackets

theorem SolvesOn.hasTransportHeatPackets_of_bandGradient_reset
    {T ν b t scale frontier α R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hb₀ : 0 ≤ b) (hbt : b < t) (ht : t < T)
    (hfrontier : 0 < frontier) (hα : 0 < α) (hR : 0 < R) (hrad : 4 * R ^ 2 ≤ α ^ 2 * scale ^ 4)
    (D : Finset WaveVector) (hlo : ∀ k ∈ D, α ≤ frequencyMagnitude k) (hhi : ∀ k ∈ D, frequencyMagnitude k ≤ R)
    (v : WaveVector → ComplexVelocity) (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hunit : (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1)
    (hgrad : (∑ k ∈ D, frequencyMagnitude k ^ 2 * velocityModeEnergy (fun x => u (x, b)) k) ≤ (frontier / 2) / scale ^ 4)
    (hterm : Real.sqrt (frontier / 2) / R ≤
      (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))).re) :
    hu.HasTransportHeatPackets D v α R (Real.sqrt (frontier / 2) / R) b t := by
  let A := Real.sqrt (frontier / 2) / R
  have hA : 0 < A := div_pos (Real.sqrt_pos.mpr (half_pos hfrontier)) hR
  let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
  let energy (q : ℝ) := ∑ k ∈ D, ∑ i : Fin 3, ‖c q k i‖ ^ 2
  have hresetEnergy : energy b ≤ (A / 2) ^ 2 := by
    apply (le_of_mul_le_mul_left · (sq_pos_of_pos hα))
    calc
      α ^ 2 * energy b ≤ ∑ k ∈ D, frequencyMagnitude k ^ 2 * velocityModeEnergy (fun x => u (x, b)) k := by
        change α ^ 2 * (∑ k ∈ D, velocityModeEnergy (fun x => u (x, b)) k) ≤ _
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hα.le (hlo k hk) 2) (velocityModeEnergy_nonneg _ _)
      _ ≤ (frontier / 2) / scale ^ 4 := hgrad
      _ ≤ (frontier / 2) / (4 * R ^ 2 / α ^ 2) :=
        div_le_div_of_nonneg_left (half_pos hfrontier).le (by positivity)
          ((div_le_iff₀ (sq_pos_of_pos hα)).mpr (hrad.trans_eq (mul_comm _ _)))
      _ = α ^ 2 * (A / 2) ^ 2 := by
        dsimp only [A]
        rw [div_pow, div_pow, Real.sq_sqrt (half_pos hfrontier).le]
        field_simp [hR.ne', hα.ne']
        ring
  have hresetRoot : Real.sqrt (energy b) ≤ A / 2 :=
    (Real.sqrt_le_sqrt hresetEnergy).trans_eq (Real.sqrt_sq (half_pos hA).le)
  have hexp : Real.exp (-(ν * α ^ 2) * (t - b)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hbt.le))
  have hsmall : ‖periodicBandPairing D (fun k => heatFactor ν (t - b) k • v k) (c b)‖ ≤ A / 2 := by
    have h := norm_periodicBandPairing_heat_le hν.le (sub_nonneg.mpr hbt.le) hα.le D hlo v (c b)
    rw [hunit, Real.sqrt_one, mul_one] at h
    exact h.trans (((mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)).trans_eq (one_mul _)).trans hresetRoot)
  exact hu.hasTransportHeatPackets_of_small_reset_pairing hν hmean hb₀ hbt ht hA hα hR D hlo hhi v hsol hunit hsmall hterm

/-- After a fixed regular prefix, the inherited heat pairing carries at
    most half the transport detector's frontier. Its convection charge
    therefore regenerates inside the clipped backward heat window. -/
theorem SolvesOn.exists_scale_transportHeatPackets_after_prefix
    {T ν r b B charge ρ upperFactor : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : r ∈ Ico 0 T) (hrb : r ≤ b) (hb : b < T)
    (hcharge : 0 < charge) (hρ : 0 < ρ) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale t R : ℝ}, r < s → s < T → Λ ≤ scale → b < t → t < T →
      ∀ cut : ℕ, 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) →
      ∀ registry : RetainedFloorTransportRegistry hu r s (charge / 16 / scale) (cut + 3),
      ∀ D : Finset WaveVector, 0 < R → R ≤ upperFactor * scale ^ 2 →
      (∀ k ∈ D, ρ * Real.sqrt scale ≤ frequencyMagnitude k) → (∀ k ∈ D, frequencyMagnitude k ≤ R) →
      ∀ v : WaveVector → ComplexVelocity, (∀ k ∈ D, waveDot k (v k) = 0) →
      (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 →
      Real.sqrt (registry.frontier / 2) / R ≤
        (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))).re →
      hu.HasTransportHeatPackets D v (ρ * Real.sqrt scale) R (Real.sqrt (registry.frontier / 2) / R) b t := by
  obtain ⟨Λ, hΛ, hprefix⟩ :=
    hu.exists_scale_floorTransportGradient_after_prefix_with_loss (B := B) hν hr hb hcharge hρ 4
  refine ⟨max Λ (4 * upperFactor ^ 2 / ρ ^ 2), hΛ.trans (le_max_left _ _), ?_⟩
  intro s scale t R hrs hs hscale hbt ht cut hcut registry D hR hRbound hlo hhi v hsol hunit hterm
  have hscale₀ : 0 < scale := zero_lt_one.trans_le (hΛ.trans ((le_max_left _ _).trans hscale))
  have hgrad : (∑ k ∈ D, frequencyMagnitude k ^ 2 * velocityModeEnergy (fun x => u (x, b)) k) ≤
      (registry.frontier / 2) / scale ^ 4 :=
    le_of_lt (lt_of_not_ge (fun h => (lt_irrefl b)
      (hprefix hrs hs ((le_max_left _ _).trans hscale) hrb cut hcut registry D hlo h)))
  have hrad : 4 * R ^ 2 ≤ (ρ * Real.sqrt scale) ^ 2 * scale ^ 4 := calc
    _ ≤ 4 * (upperFactor * scale ^ 2) ^ 2 := by gcongr
    _ = (4 * upperFactor ^ 2) * scale ^ 4 := by ring
    _ ≤ (scale * ρ ^ 2) * scale ^ 4 := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (pow_pos hρ 2)).mp ((le_max_right _ _).trans hscale)) (by positivity)
    _ = _ := by rw [mul_pow, Real.sq_sqrt hscale₀.le, mul_comm scale]
  exact hu.hasTransportHeatPackets_of_bandGradient_reset hν hmean (hr.1.trans hrb) hbt ht
    registry.frontier_pos (mul_pos hρ (Real.sqrt_pos.mpr hscale₀)) hR hrad D hlo hhi v hsol hunit hgrad hterm

set_option maxHeartbeats 1000000 in
/-- The regenerated packets give an input cluster at a strictly earlier
    time inside the same heat window. -/
theorem SolvesOn.HasTransportHeatPackets.exists_earlier_input_cluster
    {T ν α R A b t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {D : Finset WaveVector} {v : WaveVector → ComplexVelocity}
    (hpackets : hu.HasTransportHeatPackets D v α R A b t)
    (hν : 0 < ν) (hα : 0 < α) (hR : 0 < R) (hA : 0 < A) (hb : 0 ≤ b) (ht : t < T) :
    let cap := max 1 (Real.sqrt (cellEnergy 0 u₀))
    let len := ownershipHeatWindowLength ν α A cap
    let a := ownershipHeatWindowStart ν α A cap 1 b t
    let calibration := 2 * Real.sqrt len * Real.sqrt (360 * R)
    let d := (A / Real.sqrt 2) / calibration
    ∃ E > (0 : ℝ), ∃ S : Finset OwnershipInputPacketIndex, S.Nonempty ∧
      ∃ q ∈ Ioc a (t - d ^ 2 / (4 * E ^ 2)),
        d / (4 * Real.sqrt len) ≤ hu.ownershipInputClusterPower S q := by
  classical
  intro cap len a calibration d
  obtain ⟨hba, hat, hwidth, _, _, _, _, _, _, Q, hQ⟩ := hpackets
  have ha : 0 ≤ a := hb.trans hba
  let gradient (q : ℝ) := cellIntegral 0 (gradientSquared (fun x => u (x, q)))
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuousOn_physicalPeriodicSource ht).mono (Icc_subset_Icc_left ha))
  let E := max 1 W
  have hE : 0 < E := zero_lt_one.trans_le (le_max_left _ _)
  have hcap (q : ℝ) (hq : q ∈ Icc a t) : gradient q ≤ E := by
    have hclock : physicalTime 1 0 q = q := by simp [physicalTime]
    have hreg : physicalTime 1 0 q ∈ Ico 0 T := by
      rw [hclock]
      exact ⟨ha.trans hq.1, hq.2.trans_lt ht⟩
    have h := hW q hq
    rw [normalizedFourierSourceAt, dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, hclock] at h
    exact h.trans (le_max_right _ _)
  let S := (Q.image fun z => z.2.1) ∪ (Q.image fun z => z.2.2)
  have hS (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) : z.2.1 ∈ S ∧ z.2.2 ∈ S :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)⟩
  have hlen : 0 < len := ownershipHeatWindowLength_pos hν hα
  have hcal : 0 < calibration := by dsimp only [calibration]; positivity
  have hd₀ : 0 < A / Real.sqrt 2 := by positivity
  have hd : 0 < d := div_pos hd₀ hcal
  have hcharge : (A / Real.sqrt 2) ^ 2 ≤ ∑ z ∈ Q, ‖∫ q in Ioc a t,
      ⟪((calibration : ℂ) • ownershipInteractionPacketAtom (r := a) (s := t) z) q,
        normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hQ
  obtain ⟨q, hq, hpower⟩ :=
    hu.exists_earlier_ownership_input_cluster_of_calibrated_bundle ha hat ht hd₀ hcal hE Q S hS hcap hcharge
  have hbound : d / (4 * Real.sqrt len) ≤ hu.ownershipInputClusterPower S q :=
    (div_le_div_of_nonneg_left hd.le (by positivity [sub_pos.mpr hat])
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hwidth) (by norm_num))).trans hpower
  have hne : S.Nonempty := by
    by_contra! h
    rw [h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hbound
    exact (div_pos hd (by positivity)).not_ge hbound
  exact ⟨E, hE, S, hne, q, hq, hbound⟩

/-- The physical input cutoff at which the squared-ratio estimate
    reaches the prescribed dissipation payment. -/
noncomputable def transportHeatInputCutoff (ν R A payment : ℝ) : ℝ :=
  let radius := max 1 R
  max (2 * radius) (Real.sqrt (payment * (288 * radius * Real.sqrt ((5 * radius) ^ 3)) / (ν * (A / 2))))

/-- The gradient power detected in the high input slot. -/
noncomputable def transportHeatInputLevel (ν duration R A payment : ℝ) : ℝ :=
  let d := ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt duration))) / Real.sqrt 2
  d ^ 2 / (2 * (1 + payment / ν))

/-- The spatial packets and first-hit records for a regenerated
    transport source on a fixed regular block. -/
structure TransportHeatInputRegistry
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (b s R A payment : ℝ) where
  packets : Finset OwnershipSpatialSourceIndex
  extracts : ∀ {a t : ℝ}, b ≤ a → a < t → t ≤ s →
    hu.HasSpatialChargeRegistry a t ((A / 2) / 2) (Real.sqrt (360 * max 1 R) * Real.sqrt (T - b))
      (annularCutoffInputPairs (transportHeatInputCutoff ν R A payment)) (packets : Set OwnershipSpatialSourceIndex)
  records : Finset FloorTaylorEvent
  records_card : records.card ≤ 2 ^ (ownershipRegistryInputLabels packets).card
  records_first : ∀ e ∈ records, e.1 ⊆ ownershipRegistryInputLabels packets ∧ e.2 ∈ Ioc b s ∧
    hu.ownershipInputClusterPower e.1 e.2 = transportHeatInputLevel ν (T - b) R A payment ∧
    ∀ q ∈ Ico b e.2, hu.ownershipInputClusterPower e.1 q < transportHeatInputLevel ν (T - b) R A payment
  record_of : ∀ S ⊆ ownershipRegistryInputLabels packets, ∀ q ∈ Ioc b s,
    hu.ownershipInputClusterPower S b < transportHeatInputLevel ν (T - b) R A payment →
    transportHeatInputLevel ν (T - b) R A payment ≤ hu.ownershipInputClusterPower S q →
    ∃ z ∈ Ioc b q, (S, z) ∈ records
  splitRecords : Finset FloorTaylorEvent
  splitRecords_first : ∀ e ∈ splitRecords, e.1 ⊆ ownershipRegistryInputLabels packets ∧ e.2 ∈ Ioc b s ∧
    hu.ownershipInputClusterPower e.1 e.2 = transportHeatInputLevel ν (T - b) R A payment / 8 ∧
    ∀ q ∈ Ico b e.2, hu.ownershipInputClusterPower e.1 q < transportHeatInputLevel ν (T - b) R A payment / 8
  splitRecord_of : ∀ S ⊆ ownershipRegistryInputLabels packets, ∀ q ∈ Ioc b s,
    hu.ownershipInputClusterPower S b < transportHeatInputLevel ν (T - b) R A payment / 8 →
    transportHeatInputLevel ν (T - b) R A payment / 8 ≤ hu.ownershipInputClusterPower S q →
    ∃ z ∈ Ioc b q, (S, z) ∈ splitRecords

/-- The packet list and its crossing records are chosen from the
    block, frequency radius, and charge before the velocity test. -/
theorem SolvesOn.exists_transportHeatInputRegistry
    {T ν b s R A payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hb : 0 ≤ b) (hbs : b < s) (hs : s < T) (hA : 0 < A) (hpay : 0 < payment) :
    Nonempty (TransportHeatInputRegistry hu b s R A payment) := by
  have hlen := sub_pos.mpr (hbs.trans hs)
  have hR : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
  have hbound : 0 < Real.sqrt (360 * max 1 R) * Real.sqrt (T - b) := by positivity
  have hlevel : 0 < transportHeatInputLevel ν (T - b) R A payment := by
    unfold transportHeatInputLevel
    positivity
  obtain ⟨J, hJ⟩ := hu.exists_spatialChargeRegistry_on_prefix hs (half_pos (half_pos hA)) hbound
    (annularCutoffInputPairs (transportHeatInputCutoff ν R A payment))
  obtain ⟨records, hcard, hfirst, hfind⟩ :=
    hu.exists_finite_input_cluster_crossing_registry (frontier := transportHeatInputLevel ν (T - b) R A payment)
      hb hs (ownershipRegistryInputLabels J)
  obtain ⟨splitRecords, _, hsplitFirst, hsplitFind⟩ := hu.exists_finite_input_cluster_crossing_registry
    (frontier := transportHeatInputLevel ν (T - b) R A payment / 8) hb hs (ownershipRegistryInputLabels J)
  exact ⟨⟨J, fun hba hat hts => hJ (hb.trans hba) hat hts, records, hcard, hfirst, hfind,
    splitRecords, hsplitFirst, hsplitFind⟩⟩

theorem TransportHeatInputRegistry.mem_records_of_first_crossing
    {T ν b s R A payment q : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : TransportHeatInputRegistry hu b s R A payment)
    (S : Finset OwnershipInputPacketIndex) (hS : S ⊆ ownershipRegistryInputLabels registry.packets)
    (hq : q ∈ Ioc b s)
    (hhit : hu.ownershipInputClusterPower S q = transportHeatInputLevel ν (T - b) R A payment)
    (hfirst : ∀ j ∈ Ico b q, hu.ownershipInputClusterPower S j < transportHeatInputLevel ν (T - b) R A payment) :
    (S, q) ∈ registry.records := by
  obtain ⟨z, hz, hrecord⟩ := registry.record_of S hS q hq (hfirst b ⟨le_rfl, hq.1⟩) hhit.ge
  have hzeq : z = q := le_antisymm hz.2 (le_of_not_gt fun hlt =>
    (registry.records_first (S, z) hrecord).2.2.1.not_lt (hfirst z ⟨hz.1.le, hlt⟩))
  simpa only [hzeq] using hrecord

/-- The queue contains both recorded first hits and clusters inherited at
    the reset. Its frontier and spatial labels are fixed by the registry. -/
noncomputable def TransportHeatInputRegistry.queueEvents
    {T ν b s R A payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : TransportHeatInputRegistry hu b s R A payment) :
    Finset FloorTaylorEvent :=
  floorTaylorQueueEvents (ownershipRegistryInputLabels registry.packets) registry.records b
    (transportHeatInputLevel ν (T - b) R A payment) (fun S => hu.ownershipInputClusterPower S b)

/-- First hits and reset hits at the frontier for the unmarked heat charge. -/
noncomputable def TransportHeatInputRegistry.splitEvents
    {T ν b s R A payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : TransportHeatInputRegistry hu b s R A payment)
    (K : Finset ℤ) (inputs : Finset WaveVector) : Finset FloorTaylorEvent :=
  let admitted := bandAdmittedLabels (ownershipRegistryInputLabels registry.packets) K inputs
  floorTaylorQueueEvents admitted (admittedQueueRecords registry.splitRecords admitted) b
    (transportHeatInputLevel ν (T - b) R A payment / 8) (fun S => hu.ownershipInputClusterPower S b)

theorem TransportHeatInputRegistry.splitEvents_subset_admitted
    {T ν b s R A payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : TransportHeatInputRegistry hu b s R A payment)
    {K : Finset ℤ} {inputs : Finset WaveVector} {x : FloorTaylorEvent} (hx : x ∈ registry.splitEvents K inputs) :
    x.1 ⊆ bandAdmittedLabels (ownershipRegistryInputLabels registry.packets) K inputs := by
  classical
  rcases Finset.mem_union.mp hx with hrecord | hreset
  · exact (Finset.mem_filter.mp hrecord).2
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hreset
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1

/-- The auxiliary shells depend only on the assigned packet labels.
    Adjacent shells cover every band that meets one of those packets. -/
noncomputable def TransportHeatInputRegistry.traceShells
    {T ν b s R A payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : TransportHeatInputRegistry hu b s R A payment)
    (K : Finset ℤ) : Finset ℤ := by
  classical
  exact K ∪ (ownershipRegistryInputLabels registry.packets).biUnion
    (fun j => j.1.elim (fun _ => ∅) (fun d => {d.1 - 1, d.1, d.1 + 1}))

open scoped Classical in
/-- Activate a registered transport parent in the enlarged canonical
    hull. The original shell set and previously active traces are
    included, and each band of the parent gets its trace. -/
theorem TransportHeatInputRegistry.canonicalHull_insert_covers
    {γ : Type*} {T ν b s R A payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : TransportHeatInputRegistry hu b s R A payment)
    (K : Finset ℤ) (width : ℝ) (base : ℤ → Finset γ) (events active : Finset FloorTaylorEvent)
    (hactive : active ⊆ events ∪ registry.records) {e : FloorTaylorEvent} (he : e ∈ registry.records) :
    let shells := registry.traceShells K
    let allEvents := events ∪ registry.records
    let H := floorTaylorCanonicalHull (shells.image Int.toNat) width base floorTaylorEventPacketSeed allEvents
    K ⊆ shells ∧ insert e active ⊆ allEvents ∧
      (e ∈ active ∨ active.card < (insert e active).card) ∧
      (∀ k, floorTaylorCanonicalHull (K.image Int.toNat) width base floorTaylorEventPacketSeed events active k ⊆
        H (insert e active) k) ∧
      (∀ j ∈ e.1, ∀ n ∈ ownershipInputPacketModes j, n ≠ 0 →
        ∀ k, n ∈ periodicDyadicBandModes k → k ∈ shells ∧ (H (insert e active) k).Nonempty) := by
  classical
  intro shells allEvents H
  have hnew : insert e active ⊆ allEvents :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ he, hactive⟩
  have hmarked : e.1 ⊆ floorTaylorQueueMarks (insert e active) :=
    fun j hj => Finset.mem_biUnion.mpr ⟨e, Finset.mem_insert_self _ _, hj⟩
  have hlabels := (registry.records_first e he).1
  have hcover (j : OwnershipInputPacketIndex) (hj : j ∈ e.1) (n : WaveVector)
      (hn : n ∈ ownershipInputPacketModes j) (hn₀ : n ≠ 0) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) :
      k ∈ shells := by
    cases hp : j.1 with
    | inl h =>
      exact (hn₀ (by simpa only [ownershipInputPacketModes, hp, Sum.elim_inl, Finset.mem_singleton] using hn)).elim
    | inr d =>
      have hd : n ∈ periodicDyadicBandModes d.1 := by
        simpa only [ownershipInputPacketModes, hp, Sum.elim_inr] using hn
      have h₁ : k ≤ d.1 + 1 := by
        by_contra! h
        exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show d.1 + 2 ≤ k by omega)) hd hk
      have h₂ : d.1 ≤ k + 1 := by
        by_contra! h
        exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show k + 2 ≤ d.1 by omega)) hk hd
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hlabels hj, ?_⟩)
      simp only [hp, Sum.elim_inr, Finset.mem_insert, Finset.mem_singleton]
      omega
  let D := (ownershipInputClusterModes e.1).erase 0
  have hD₀ : (0 : WaveVector) ∉ D := Finset.notMem_erase _ _
  refine ⟨Finset.subset_union_left, hnew, ?_, ?_, ?_⟩
  · by_cases he' : e ∈ active
    · exact Or.inl he'
    · exact Or.inr (by rw [Finset.card_insert_of_notMem he']; exact Nat.lt_succ_self _)
  · intro k tag htag
    letI : DecidableEq (γ ⊕ FloorTaylorEvent) := Classical.decEq _
    letI : DecidableEq FloorTaylorEvent := Classical.decEq _
    let embed : γ ↪ γ ⊕ FloorTaylorEvent := ⟨Sum.inl, Sum.inl_injective⟩
    have hshells : K.image Int.toNat ⊆ shells.image Int.toNat := by
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hk)
    have htag' : tag ∈ (base k).map embed ∨ tag ∈ (active ∩ events).biUnion
        (fun record => floorTaylorCanonicalTraceTags (K.image Int.toNat) width floorTaylorEventPacketSeed record k) :=
      Finset.mem_union.mp htag
    change tag ∈ (base k).map embed ∪ (insert e active ∩ allEvents).biUnion
      (fun record => floorTaylorCanonicalTraceTags (shells.image Int.toNat) width floorTaylorEventPacketSeed record k)
    rcases htag' with hseed | hold
    · exact Finset.mem_union_left _ hseed
    · obtain ⟨record, hr, htag⟩ := Finset.mem_biUnion.mp hold
      obtain ⟨hrActive, hrEvents⟩ := Finset.mem_inter.mp hr
      have hrNew : record ∈ insert e active ∩ allEvents := Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem hrActive, Finset.mem_union_left _ hrEvents⟩
      unfold floorTaylorCanonicalTraceTags at htag
      split_ifs at htag with htrace
      · obtain ⟨p, hp⟩ := htrace
        have hp' : p ∈ periodicCanonicalTrace (shells.image Int.toNat) width (floorTaylorEventPacketSeed record) k := by
          rcases hp with ⟨c, hc, h₀, h₁, hseed⟩ | ⟨a, ha, b, hb, c, hc, x, y, z, hseed, hnear, hpos⟩
          · exact Or.inl ⟨c, hshells hc, h₀, h₁, hseed⟩
          · exact Or.inr ⟨a, hshells ha, b, hshells hb, c, hshells hc, x, y, z, hseed, hnear, hpos⟩
        have htrace' : (periodicCanonicalTrace (shells.image Int.toNat) width (floorTaylorEventPacketSeed record) k).Nonempty :=
          ⟨p, hp'⟩
        have hnewTag : tag ∈ floorTaylorCanonicalTraceTags (shells.image Int.toNat) width floorTaylorEventPacketSeed record k := by
          simpa only [floorTaylorCanonicalTraceTags, if_pos htrace'] using htag
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨record, hrNew, hnewTag⟩)
      · exact (Finset.notMem_empty _ htag).elim
  · intro j hj n hn hn₀ k hk
    have hnD : n ∈ D := Finset.mem_erase.mpr ⟨hn₀, Finset.mem_biUnion.mpr ⟨j, hj, hn⟩⟩
    exact floorTaylorCanonicalHull_covers_selected_input_bands shells width base allEvents (insert e active)
      hnew D hD₀ e.1 hmarked
      (fun j hj n hn k hk =>
        hcover j hj n (Finset.mem_inter.mp hn).2 (Finset.mem_erase.mp (Finset.mem_inter.mp hn).1).1 k hk)
      j hj n (Finset.mem_inter.mpr ⟨hnD, hn⟩) k hk

/-- An outside-shell transport detector uses the lower or upper
    frequency radius of the retained block. -/
noncomputable def RecurrentBlockBandExit.transportRadii
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds) : Finset ℝ :=
  {8 * floor, 4 * (4 * periodicDyadicScale ((e.cutoff + 3 : ℕ) : ℤ))}

open scoped Classical in
/-- A bounded source charge with a specified high input slot and an
    earlier cluster crossing at that input. -/
def SolvesOn.HasTransportHighInputRecord
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (D : Finset WaveVector) (α R A b t payment : ℝ) (labels : Set OwnershipSpatialSourceIndex := Set.univ) : Prop :=
  let cap := max 1 (Real.sqrt (cellEnergy 0 u₀))
  let len := T - b
  let a := ownershipHeatWindowStart ν α A cap 1 b t
  let cutoff := transportHeatInputCutoff ν R A payment
  let cut := annularCutoffModes cutoff
  let d := ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt len))) / Real.sqrt 2
  let level := transportHeatInputLevel ν len R A payment
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  ∃ second : Bool, ∃ Q : Finset OwnershipInteractionPacketIndex,
    let high (z : OwnershipInteractionPacketIndex) := if second then z.2.2 else z.2.1
    (∀ z ∈ Q, z.2 ∈ labels ∧ z.2.MeetsConvectionSupport cut D ∧
      ∃ k ∈ ownershipInputPacketModes (high z) ∩ cut, α / 4 < frequencyMagnitude k) ∧
    d ^ 2 ≤ (∑ z ∈ Q, ‖∫ q in Ioc a t, ⟪ownershipInteractionPacketAtom (r := a) (s := t) z q, F q⟫_ℂ‖ ^ 2) ∧
    let S := Q.image high
    S.Nonempty ∧
    (∀ k ∈ ownershipInputClusterModes S, α / 16 ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ 4 * cutoff) ∧
    ∃ w ∈ Ioo a t, level ≤ hu.ownershipInputClusterPower S w ∧
      (level ≤ hu.ownershipInputClusterPower S b ∨ ∃ q ∈ Ioc b w,
        hu.ownershipInputClusterPower S q = level ∧
        ∀ j ∈ Ico b q, hu.ownershipInputClusterPower S j < level)

/-- Split a charged heat bundle by whether both of its input packets are
    marked. A charged complementary bundle has one entirely unmarked slot. -/
theorem SolvesOn.HasTransportHighInputRecord.marked_or_unmarkedPacketCharge
    {T ν α R A b t payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {D : Finset WaveVector} {J : Finset OwnershipSpatialSourceIndex}
    (h : hu.HasTransportHighInputRecord D α R A b t payment (J : Set OwnershipSpatialSourceIndex))
    (marked : Finset OwnershipInputPacketIndex) :
    let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 b t
    let cut := annularCutoffModes (transportHeatInputCutoff ν R A payment)
    let d := ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt (T - b)))) / Real.sqrt 2
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let mass (z : OwnershipInteractionPacketIndex) :=
      ‖∫ q in Ioc a t, ⟪ownershipInteractionPacketAtom (r := a) (s := t) z q, F q⟫_ℂ‖ ^ 2
    (∃ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2 ∈ ownershipMarkedInputPairs J marked ∧ z.2.MeetsConvectionSupport cut D) ∧
      d ^ 2 / 2 ≤ ∑ z ∈ Q, mass z) ∨
    ∃ second : Bool, ∃ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2 ∈ J ∧ z.2.MeetsConvectionSupport cut D ∧ (if second then z.2.2 else z.2.1) ∉ marked) ∧
      (d / 2) ^ 2 ≤ ∑ z ∈ Q, mass z := by
  classical
  intro a cut d F mass
  obtain ⟨_, Q, hQ, hmass, _⟩ := h
  let M := Q.filter fun z => z.2 ∈ ownershipMarkedInputPairs J marked
  let U := Q \ M
  by_cases hsmall : ∑ z ∈ U, mass z < d ^ 2 / 2
  · have hsum : (∑ z ∈ U, mass z) + (∑ z ∈ M, mass z) = ∑ z ∈ Q, mass z :=
      Finset.sum_sdiff (Finset.filter_subset _ _)
    have hmarked : d ^ 2 / 2 ≤ ∑ z ∈ M, mass z := by linarith only [hsum, hmass, hsmall]
    exact Or.inl ⟨M, fun z hz => ⟨(Finset.mem_filter.mp hz).2, (hQ z (Finset.mem_filter.mp hz).1).2.1⟩, hmarked⟩
  have hU : d ^ 2 / 2 ≤ ∑ z ∈ U, mass z := le_of_not_gt hsmall
  let L := U.filter fun z => z.2.1 ∉ marked
  let H := U \ L
  have hhalf : 2 * (d / 2) ^ 2 = d ^ 2 / 2 := by ring
  have hUnmarked (z : OwnershipInteractionPacketIndex) (hz : z ∈ U) :
      z.2 ∈ J ∧ z.2.MeetsConvectionSupport cut D ∧ z.2 ∉ ownershipMarkedInputPairs J marked := by
    obtain ⟨hzQ, hzM⟩ := Finset.mem_sdiff.mp hz
    exact ⟨(hQ z hzQ).1, (hQ z hzQ).2.1, fun h => hzM (Finset.mem_filter.mpr ⟨hzQ, h⟩)⟩
  refine Or.inr ?_
  by_cases hleft : (d / 2) ^ 2 ≤ ∑ z ∈ L, mass z
  · refine ⟨false, L, ?_, hleft⟩
    intro z hz
    obtain ⟨hzU, hzL⟩ := Finset.mem_filter.mp hz
    exact ⟨(hUnmarked z hzU).1, (hUnmarked z hzU).2.1, hzL⟩
  · have hsplit := Finset.sum_sdiff (f := mass) (Finset.filter_subset (fun z => z.2.1 ∉ marked) U)
    refine ⟨true, H, ?_, ?_⟩
    · intro z hz
      obtain ⟨hzU, hzL⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hzJ, hsupport, hnot⟩ := hUnmarked z hzU
      have hz₁ : z.2.1 ∈ marked := not_not.mp fun hz₁ => hzL (Finset.mem_filter.mpr ⟨hzU, hz₁⟩)
      exact ⟨hzJ, hsupport, fun hz₂ => hnot (Finset.mem_filter.mpr ⟨hzJ, hz₁, hz₂⟩)⟩
    · change _ ≤ ∑ z ∈ U \ L, mass z
      linarith only [hhalf, hU, hsplit, lt_of_not_ge hleft]

set_option maxHeartbeats 2000000 in
/-- A charged heat bundle either has a contribution with both inputs
    marked or gives an earlier unmarked input at the assigned split frontier. -/
theorem TransportHeatInputRegistry.markedCharge_or_splitInput
    {T ν α R A b s t payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {D : Finset WaveVector}
    (registry : TransportHeatInputRegistry hu b s R A payment)
    (hrecord : hu.HasTransportHighInputRecord D α R A b t payment (registry.packets : Set OwnershipSpatialSourceIndex))
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < t) (ht : t ≤ s) (hs : s < T) (hA : 0 < A) (hpay : 0 ≤ payment)
    (K : Finset ℤ) (inputs : Finset WaveVector)
    (hinputs : annularCutoffModes (transportHeatInputCutoff ν R A payment) ⊆ inputs)
    (active : Finset FloorTaylorEvent) :
    let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 b t
    let cut := annularCutoffModes (transportHeatInputCutoff ν R A payment)
    let d := ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt (T - b)))) / Real.sqrt 2
    let frontier := transportHeatInputLevel ν (T - b) R A payment / 8
    let labels := ownershipRegistryInputLabels registry.packets
    let marked := floorTaylorQueueMarks active
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    (dissipationMeasure T ν 0 u (Ioc a t)).toReal ≤ payment →
    (∃ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2 ∈ ownershipMarkedInputPairs registry.packets marked ∧ z.2.MeetsConvectionSupport cut D) ∧
      d ^ 2 / 2 ≤ ∑ z ∈ Q, ‖∫ q in Ioc a t,
        ⟪ownershipInteractionPacketAtom (r := a) (s := t) z q, F q⟫_ℂ‖ ^ 2) ∨
    (∃ x ∈ registry.splitEvents K inputs, x ∉ active ∧ (x.2 = b ∨ x.2 ∈ Ioo b t)) ∨
    EarlierUnadmittedInputEvent labels (bandAdmittedLabels labels K inputs) registry.splitRecords
      (fun P => hu.ownershipInputClusterPower P b) inputs b frontier t := by
  classical
  intro a cut d frontier labels marked F htail
  rcases hrecord.marked_or_unmarkedPacketCharge marked with hmarked | ⟨second, Q, hQ, hmass⟩
  · exact Or.inl hmarked
  have ha : b ≤ a := le_max_left _ _
  have hat : a < t := by
    obtain ⟨_, _, _, _, _, _, w, hw, _, _⟩ := hrecord
    exact hw.1.trans hw.2
  have htT := ht.trans_lt hs
  let W := 1 + payment / ν
  have hW : 0 < W := by dsimp only [W]; positivity
  have hlen : 0 < T - b := sub_pos.mpr (hbt.trans htT)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hfrontier : 0 < frontier := by dsimp only [frontier, transportHeatInputLevel]; positivity
  let slot (z : OwnershipInteractionPacketIndex) := if second then z.2.2 else z.2.1
  let opposite (z : OwnershipInteractionPacketIndex) := if second then z.2.1 else z.2.2
  let P := Q.image slot
  let L := Q.image opposite
  have hbudget : (∫ q in Ioc a t, hu.ownershipInputClusterPower L q) ≤ W := calc
    _ ≤ ∫ q in Ioc a t, cellIntegral 0 (gradientSquared (fun x => u (x, q))) :=
      hu.integral_ownershipInputClusterPower_le_gradient (hb.trans ha) htT L 0
    _ ≤ payment / ν := by
      rw [le_div_iff₀ hν, mul_comm, hu.viscosity_mul_integral_slice_gradientSquared hν.le (hb.trans ha) hat.le htT 0]
      exact htail
    _ ≤ _ := le_add_of_nonneg_left zero_le_one
  obtain ⟨w, hw, hpower⟩ := hu.exists_earlier_ownership_residual_input_power_of_integral
    (hb.trans ha) hat htT (half_pos hd) hW Q L P second
    (fun z hz => Finset.mem_image_of_mem opposite hz) (fun z hz => Finset.mem_image_of_mem slot hz) hbudget hmass
  have hP (j : OwnershipInputPacketIndex) (hj : j ∈ P) :
      j ∈ labels ∧ j ∉ marked ∧ (ownershipInputPacketModes j ∩ inputs).Nonempty := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hzJ, hsupport, hnew⟩ := hQ z hz
    obtain ⟨hleft, hright⟩ := hsupport.meets_both_inputs
    refine ⟨?_, hnew, ?_⟩
    · cases second
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hzJ)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hzJ)
    · have hsub {j : OwnershipInputPacketIndex} : ownershipInputPacketModes j ∩ cut ⊆
          ownershipInputPacketModes j ∩ inputs := fun n hn =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hn).1, hinputs (Finset.mem_inter.mp hn).2⟩
      cases second
      · exact hleft.mono hsub
      · exact hright.mono hsub
  have htwice : 2 * frontier ≤ hu.ownershipInputClusterPower P w := calc
    _ = (d / 2) ^ 2 / (2 * W) := by
      change 2 * ((d ^ 2 / (2 * W)) / 8) = _
      ring
    _ ≤ _ := hpower
  rcases split_recovered_input_cluster labels P registry.splitRecords active K inputs hfrontier
      (ha.trans hw.1.le) hw.2 ht registry.splitRecord_of (fun j hj => (hP j hj).1) htwice
      (fun j hj => ⟨fun hm => (hP j hj).2.1 (Finset.mem_inter.mp hm).1, (hP j hj).2.2⟩) with
    ⟨x, hx, _, _, hwhen, hcard⟩ | hout
  · refine Or.inr (Or.inl ⟨x, hx, ?_, hwhen.imp id (fun hxw => ⟨hxw.1, hxw.2.trans_lt hw.2⟩)⟩)
    intro hactive
    exact (lt_irrefl _) (by simpa only [Finset.insert_eq_of_mem hactive] using hcard)
  · exact Or.inr (Or.inr hout)

set_option maxHeartbeats 1600000 in
/-- A charged bundle in the cutoff resolves to a high input slot and an earlier
    gradient crossing. Both heat routes use the same packet-to-crossing step. -/
private theorem SolvesOn.transportHighInputRecord_of_cutoffPackets
    {T ν α R A b t payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) {D : Finset WaveVector}
    (hν : 0 < ν) (hα : 0 < α) (hA : 0 < A) (hb : 0 ≤ b) (ht : t < T) (hpayment : 0 < payment)
    (hband : ∀ k ∈ D, α ≤ frequencyMagnitude k)
    {labels : Set OwnershipSpatialSourceIndex} {Q : Finset OwnershipInteractionPacketIndex} :
    let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 b t
    let cutoff := transportHeatInputCutoff ν R A payment
    let charge := (A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt (T - b)))
    b ≤ a → a < t → (dissipationMeasure T ν 0 u (Ioc a t)).toReal < payment →
    (∀ z ∈ Q, z.2 ∈ labels ∧ z.2.MeetsConvectionSupport (annularCutoffModes cutoff) D) →
    charge ^ 2 ≤ (∑ z ∈ Q, ‖∫ q in Ioc a t, ⟪ownershipInteractionPacketAtom (r := a) (s := t) z q,
      normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2) →
    hu.HasTransportHighInputRecord D α R A b t payment labels := by
  classical
  intro a cutoff charge hba hat hunpaid hQ' hmass
  let len := T - b
  let radius := max 1 R
  let cut := annularCutoffModes cutoff
  have hlen : 0 < len := sub_pos.mpr (hba.trans_lt (hat.trans ht))
  have hradius : 0 < radius := zero_lt_one.trans_le (le_max_left _ _)
  let sourceMass (z : OwnershipInteractionPacketIndex) :=
    ‖∫ q in Ioc a t, ⟪ownershipInteractionPacketAtom (r := a) (s := t) z q,
      normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2
  let highContact (j : OwnershipInputPacketIndex) :=
    ∃ k ∈ ownershipInputPacketModes j ∩ cut, α / 4 < frequencyMagnitude k
  have hcontact (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) : highContact z.2.1 ∨ highContact z.2.2 := by
    obtain ⟨l, hl, m, hm, hD⟩ := (hQ' z hz).2
    have hlm := (hband (l + m) hD).trans (frequencyMagnitude_add_le l m)
    by_cases hleft : α / 4 < frequencyMagnitude l
    · exact Or.inl ⟨l, hl, hleft⟩
    · exact Or.inr ⟨m, hm, by linarith only [hα, hlm, le_of_not_gt hleft]⟩
  let Q₀ := Q.filter (fun z => highContact z.2.1)
  let Q₁ := Q \ Q₀
  let d := charge / Real.sqrt 2
  have hd : 0 < d := by dsimp only [d, charge]; positivity
  have hhalf : d ^ 2 = charge ^ 2 / 2 := by dsimp only [d]; rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hsum : ∑ z ∈ Q₁, sourceMass z + ∑ z ∈ Q₀, sourceMass z = ∑ z ∈ Q, sourceMass z :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  change charge ^ 2 ≤ ∑ z ∈ Q, sourceMass z at hmass
  have hselect : ∃ second : Bool, ∃ P ⊆ Q, d ^ 2 ≤ ∑ z ∈ P, sourceMass z ∧
      ∀ z ∈ P, highContact (if second then z.2.2 else z.2.1) := by
    by_cases hleft : d ^ 2 ≤ ∑ z ∈ Q₀, sourceMass z
    · exact ⟨false, Q₀, Finset.filter_subset _ _, hleft, fun z hz => (Finset.mem_filter.mp hz).2⟩
    · refine ⟨true, Q₁, Finset.sdiff_subset, ?_, ?_⟩
      · linarith only [hhalf, hsum, hmass, lt_of_not_ge hleft]
      · intro z hz
        obtain ⟨hzQ, hz₀⟩ := Finset.mem_sdiff.mp hz
        exact (hcontact z hzQ).resolve_left fun h => hz₀ (Finset.mem_filter.mpr ⟨hzQ, h⟩)
  obtain ⟨second, P, hP, hPmass, hPcontact⟩ := hselect
  let high (z : OwnershipInteractionPacketIndex) := if second then z.2.2 else z.2.1
  let opp (z : OwnershipInteractionPacketIndex) := if second then z.2.1 else z.2.2
  let S := P.image high
  let L := P.image opp
  let W := 1 + payment / ν
  let level := d ^ 2 / (2 * W)
  have hW : 0 < W := by dsimp only [W]; positivity
  have hlevel : 0 < level := by dsimp only [level]; positivity
  have hbudget : (∫ q in Ioc a t, hu.ownershipInputClusterPower L q) ≤ W := calc
    _ ≤ ∫ q in Ioc a t, cellIntegral 0 (gradientSquared (fun x => u (x, q))) :=
      hu.integral_ownershipInputClusterPower_le_gradient (hb.trans hba) ht L 0
    _ ≤ payment / ν := by
      rw [le_div_iff₀ hν, mul_comm, hu.viscosity_mul_integral_slice_gradientSquared hν.le (hb.trans hba) hat.le ht 0]
      exact hunpaid.le
    _ ≤ _ := le_add_of_nonneg_left zero_le_one
  obtain ⟨w, hw, hpower⟩ := hu.exists_earlier_ownership_residual_input_power_of_integral
    (hb.trans hba) hat ht hd hW P L S second
    (fun z hz => Finset.mem_image_of_mem opp hz) (fun z hz => Finset.mem_image_of_mem high hz) hbudget hPmass
  have hne : S.Nonempty := by
    by_contra! h
    rw [h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hpower
    exact hlevel.not_ge hpower
  have hbands (k : WaveVector) (hk : k ∈ ownershipInputClusterModes S) :
      α / 16 ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ 4 * cutoff := by
    obtain ⟨j, hj, hk'⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨m, hm, hhigh⟩ := hPcontact z hz
    have hlow := quarter_floor_le_frequencyMagnitude_of_high_packet (div_nonneg hα.le (by norm_num))
      ⟨m, (Finset.mem_inter.mp hm).1, hhigh⟩ hk'
    exact ⟨by simpa only [div_div, show (4 : ℝ) * 4 = 16 by norm_num] using hlow,
      ownershipInputPacket_frequency_le_of_cutoff_overlap ⟨m, hm⟩ hk'⟩
  refine ⟨second, P, (fun z hz => ⟨(hQ' z (hP hz)).1, (hQ' z (hP hz)).2, hPcontact z hz⟩),
    hPmass, hne, hbands, w, hw, hpower, ?_⟩
  by_cases hreset : level ≤ hu.ownershipInputClusterPower S b
  · exact Or.inl hreset
  obtain ⟨q, hq, heq, hfirst⟩ := exists_first_crossing (hba.trans hw.1.le)
    ((hu.continuousOn_ownershipInputClusterPower (hw.2.trans ht) S).mono (Icc_subset_Icc_left hb))
    (lt_of_not_ge hreset) hpower
  exact Or.inr ⟨q, hq, heq, hfirst⟩

/-- The squared profile norm after heat transport is bounded by the
    squared component norm of the original Fourier test. -/
theorem sum_sq_norm_heatProfile_le_component_power {ν δ : ℝ}
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (D : Finset WaveVector) (w : WaveVector → ComplexVelocity) :
    (∑ k ∈ D, ‖heatFactor ν δ k • w k‖ ^ 2) ≤ ∑ k ∈ D, ∑ i : Fin 3, ‖w k i‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro k _
  have hheat : 0 ≤ heatFactor ν δ k := Real.exp_nonneg _
  have hheat₁ : heatFactor ν δ k ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (viscousRate_nonneg hν k)) hδ)
  rw [norm_real_smul_complexVelocity, abs_of_nonneg hheat]
  refine (pow_le_pow_left₀ (mul_nonneg hheat (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) hheat₁) 2).trans ?_
  let E := ∑ i : Fin 3, ‖w k i‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : ‖w k‖ ≤ Real.sqrt E := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg ‖w k j‖) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans_eq (Real.sq_sqrt hE)

set_option maxHeartbeats 1600000 in
/-- An already charged backward heat cutoff supplies the actual packets of
    the assigned registry and a crossing from one of their two input slots. -/
theorem SolvesOn.HasTransportHeatPackets.highInputRecord_of_lowInputCharge
    {T ν α R A b t payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {D : Finset WaveVector} {w : WaveVector → ComplexVelocity}
    (hpackets : hu.HasTransportHeatPackets D w α R A b t)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hα : 0 < α) (hA : 0 < A)
    (hb : 0 ≤ b) (ht : t < T) (hpayment : 0 < payment)
    (hband : ∀ k ∈ D, α ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R)
    (hsol : ∀ k ∈ D, waveDot k (w k) = 0)
    (hunit : (∑ k ∈ D, ∑ i : Fin 3, ‖w k i‖ ^ 2) = 1)
    {labels : Set OwnershipSpatialSourceIndex}
    (hregistry : ∀ {a}, b ≤ a → a < t →
      hu.HasSpatialChargeRegistry a t ((A / 2) / 2) (Real.sqrt (360 * max 1 R) * Real.sqrt (T - b))
        (annularCutoffInputPairs (transportHeatInputCutoff ν R A payment)) labels) :
    let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 b t
    let cutoff := transportHeatInputCutoff ν R A payment
    (dissipationMeasure T ν 0 u (Ioc a t)).toReal < payment →
    (A / 2) / 2 ≤ ‖∫ τ in Ioc (normalizedTime 1 t a) (normalizedTime 1 t t),
      normalizedLowInputPairing D 1 t cutoff u (fun τ k => heatFactor ν (t - physicalTime 1 t τ) k • w k) τ‖ →
    hu.HasTransportHighInputRecord D α R A b t payment labels := by
  intro a cutoff hunpaid hlow
  obtain ⟨hba, hat, _⟩ := hpackets
  let radius := max 1 R
  let z (q : ℝ) (k : WaveVector) := heatFactor ν (t - q) k • w k
  have hD₀ : 0 ∉ D := by
    intro h
    have hz := (hband 0 h).1
    simp [frequencyMagnitude] at hz
    exact hα.not_ge hz
  have hD (k : WaveVector) (hk : k ∈ D) : frequencyMagnitude k ≤ radius * 1 := by
    rw [mul_one]
    exact (hband k hk).2.trans (le_max_right 1 R)
  have hz (k : WaveVector) (_ : k ∈ D) : ContinuousOn (fun q => z q k) (Icc a t) :=
    continuousOn_heat_weighted k continuousOn_const
  have hzsol (q : ℝ) (_ : q ∈ Icc a t) (k : WaveVector) (hk : k ∈ D) : waveDot k (z q k) = 0 := by
    change waveDot k (heatFactor ν (t - q) k • w k) = 0
    rw [show heatFactor ν (t - q) k • w k = (heatFactor ν (t - q) k : ℂ) • w k from
      funext fun _ => Complex.real_smul.symm, waveDot_smul, hsol k hk, mul_zero]
  have hzpower (q : ℝ) (hq : q ∈ Icc a t) : 1 * (∑ k ∈ D, ‖z q k‖ ^ 2) ≤ (1 : ℝ) ^ 2 := by
    rw [one_mul, one_pow, ← hunit]
    exact sum_sq_norm_heatProfile_le_component_power hν.le (sub_nonneg.mpr hq.2) D w
  obtain ⟨Q, hQ, hmass⟩ := hu.short_lowInput_ownership_packets_in_registry
    (origin := t) (scale := 1) (B := 1) (R := radius) (ratio := cutoff)
    hν hmean zero_lt_one (hb.trans hba) hat ht (zero_lt_one.trans_le (le_max_left 1 R)) zero_lt_one
    (half_pos (half_pos hA)) (sub_pos.mpr (hba.trans_lt (hat.trans ht))) D hD₀ hD
    (by simpa only [one_pow, one_mul] using sub_le_sub ht.le hba) z hz hzsol hzpower
    (by simpa only [Complex.ofReal_one, inv_one, one_smul] using hlow)
    (by simpa only [one_pow, mul_one] using hregistry hba hat)
  exact hu.transportHighInputRecord_of_cutoffPackets hν hα hA hb ht hpayment
    (fun k hk => (hband k hk).1) hba hat hunpaid
    (by simpa only [mul_one] using hQ) (by simpa only [one_pow, mul_one] using hmass)

set_option maxHeartbeats 1900000 in
/-- The shellwise split is applied to the original heat-adjoint work.
    Below the payment threshold, one input slot retains positive charge
    and meets the output frequencies through the actual Fourier sums. -/
theorem SolvesOn.HasTransportHeatPackets.payment_or_highInputRecord_in_registry
    {T ν α R A b t payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {D : Finset WaveVector} {v : WaveVector → ComplexVelocity}
    (hpackets : hu.HasTransportHeatPackets D v α R A b t)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hα : 0 < α) (hA : 0 < A)
    (hb : 0 ≤ b) (ht : t < T) (hpayment : 0 < payment)
    (hband : ∀ k ∈ D, α ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R)
    (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hunit : (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1)
    {labels : Set OwnershipSpatialSourceIndex}
    (hregistry : ∀ {a}, b ≤ a → a < t →
      hu.HasSpatialChargeRegistry a t ((A / 2) / 2) (Real.sqrt (360 * max 1 R) * Real.sqrt (T - b))
        (annularCutoffInputPairs (transportHeatInputCutoff ν R A payment)) labels) :
    let cap := max 1 (Real.sqrt (cellEnergy 0 u₀))
    let a := ownershipHeatWindowStart ν α A cap 1 b t
    payment ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal ∨
      hu.HasTransportHighInputRecord D α R A b t payment labels := by
  classical
  intro cap a
  obtain ⟨hba, hat, _, hcharge, _⟩ := hpackets
  by_cases hpays : payment ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal
  · exact Or.inl hpays
  right
  let len := T - b
  let radius := max 1 R
  let C := 288 * radius * Real.sqrt ((5 * radius) ^ 3)
  let cutoff := transportHeatInputCutoff ν R A payment
  have hlen : 0 < len := sub_pos.mpr (hba.trans_lt (hat.trans ht))
  have hwidth : t - a ≤ len := sub_le_sub ht.le hba
  have hradius : 0 < radius := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hratio : 2 * radius ≤ cutoff := le_max_left _ _
  have hcost : payment ≤ ν * (A / 2) * cutoff ^ 2 / C := by
    let target := payment * C / (ν * (A / 2))
    have htarget : 0 ≤ target := by dsimp only [target]; positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg target)
      (show Real.sqrt target ≤ cutoff from le_max_right _ _) 2
    rw [Real.sq_sqrt htarget] at hsq
    apply (le_div_iff₀ hC).mpr
    exact ((div_le_iff₀ (mul_pos hν (half_pos hA))).mp hsq).trans_eq (by ring)
  have hD₀ : 0 ∉ D := by
    intro h
    have hz := (hband 0 h).1
    simp [frequencyMagnitude] at hz
    exact hα.not_ge hz
  have hprofile : (1 : ℝ) ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ 1 := by
    rw [one_pow, one_mul, ← hunit]
    simpa only [norm_real_smul_complexVelocity, heatFactor, mul_zero, Real.exp_zero, abs_one, one_mul] using
      sum_sq_norm_heatProfile_le_component_power hν.le (δ := 0) le_rfl D v
  have hsplit := hu.annular_heat_charge_amplified_payment_or_lowInput_packets_in_registry
    (scale := 1) (R := radius) (ratio := cutoff) hν hmean le_rfl (hb.trans hba) hat ht (le_max_left _ _)
    hratio (half_pos hA) hlen (by simpa only [one_pow, one_mul] using hwidth) 0 D hD₀ v
    (fun k hk => by simpa only [mul_one] using (hband k hk).2.trans (le_max_right 1 R))
    hsol hprofile (by simpa only [one_pow, one_mul] using hcharge)
    (by simpa only [mul_one] using hregistry hba hat)
  rcases hsplit with hpay | ⟨Q, hQ, hmass⟩
  · exact (hpays (hcost.trans (by simpa only [C, inv_one, mul_one] using hpay))).elim
  exact hu.transportHighInputRecord_of_cutoffPackets hν hα hA hb ht hpayment
    (fun k hk => (hband k hk).1) hba hat (lt_of_not_ge hpays)
    (by simpa only [mul_one] using hQ) (by simpa only [mul_one] using hmass)

theorem SolvesOn.HasTransportHeatPackets.payment_or_highInputRecord
    {T ν α R A b t payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {D : Finset WaveVector} {v : WaveVector → ComplexVelocity}
    (hpackets : hu.HasTransportHeatPackets D v α R A b t)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hα : 0 < α) (hA : 0 < A)
    (hb : 0 ≤ b) (ht : t < T) (hpayment : 0 < payment)
    (hband : ∀ k ∈ D, α ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R)
    (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hunit : (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1) :
    let cap := max 1 (Real.sqrt (cellEnergy 0 u₀))
    let a := ownershipHeatWindowStart ν α A cap 1 b t
    payment ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal ∨
      hu.HasTransportHighInputRecord D α R A b t payment := by
  refine hpackets.payment_or_highInputRecord_in_registry hν hmean hα hA hb ht hpayment hband hsol hunit ?_
  intro a hba hat
  have hlen := sub_pos.mpr (hba.trans_lt (hat.trans ht))
  have hR := zero_lt_one.trans_le (le_max_left 1 R)
  exact hu.hasSpatialChargeRegistry_univ (hb.trans hba) hat ht (half_pos (half_pos hA)) (by positivity) _

/-- The normalized velocity test of the recorded packet cluster at its
    own first crossing. -/
def HeatInputVelocityParent (u : Velocity) (b q cutoff level : ℝ) (S : Finset OwnershipInputPacketIndex) : Prop :=
  let D := ownershipInputClusterModes S
  (∀ k ∈ D, frequencyMagnitude k ≤ 4 * cutoff) ∧
  level ≤ ∑ k ∈ D, frequencyMagnitude k ^ 2 * velocityModeEnergy (fun x => u (x, q)) k ∧
  ∃ v : WaveVector → ComplexVelocity, (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
    (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
    Real.sqrt level / (4 * cutoff) ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, q)))).re ∧
    ∀ a ∈ Ico b q, ‖periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, a)))‖ <
      (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, q)))).re

/-- Cutting off above the complete detector band preserves its energy,
    its normalized coefficient, and its least crossing time. -/
theorem HeatInputVelocityParent.lowFrequencyVelocity {T ν b q cutoff level M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {S : Finset OwnershipInputPacketIndex} (h : HeatInputVelocityParent u b q cutoff level S)
    (hb : 0 ≤ b) (hbq : b ≤ q) (hq : q < T) (hM : 4 * cutoff ≤ M)
    (hzero : (0 : WaveVector) ∉ ownershipInputClusterModes S) :
    HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity M (fun x => u (x, z.2)) z.1) b q cutoff level S := by
  let D := ownershipInputClusterModes S
  let U : Velocity := fun z => periodicLowFrequencyVelocity M (fun x => u (x, z.2)) z.1
  obtain ⟨hband, henergy, v, hv, hsol, hunit, hhit, hfirst⟩ := h
  have hcoeff (a : ℝ) (ha : a ∈ Icc b q) (k : WaveVector) (hk : k ∈ D) :
      velocityFourierCoeff (fun x => U (x, a)) k = velocityFourierCoeff (fun x => u (x, a)) k := by
    have hreg := hu.smoothPeriodicSolenoidal_slice (show a ∈ Ico 0 T from ⟨hb.trans ha.1, ha.2.trans_lt hq⟩)
    have hmem : k ∈ annularCutoffModes M := mem_annularCutoffModes.mpr
      ⟨fun h => hzero (h ▸ hk), (hband k hk).trans hM⟩
    simpa only [U, if_pos hmem] using velocityFourierCoeff_periodicLowFrequencyVelocity hreg M k
  have hpair (a : ℝ) (ha : a ∈ Icc b q) :
      periodicBandPairing D v (velocityFourierCoeff (fun x => U (x, a))) =
        periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, a))) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hcoeff a ha k hk]
  refine ⟨hband, henergy.trans_eq ?_, v, hv, hsol, hunit, ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro k hk
    unfold velocityModeEnergy
    rw [hcoeff q ⟨hbq, le_rfl⟩ k hk]
  · rw [hpair q ⟨hbq, le_rfl⟩]
    exact hhit
  · intro a ha
    rw [hpair a (Ico_subset_Icc_self ha), hpair q ⟨hbq, le_rfl⟩]
    exact hfirst a ha

theorem HeatInputVelocityParent.toAnnularVelocityParent
    {u : Velocity} {b q t cutoff level : ℝ} {S : Finset OwnershipInputPacketIndex}
    (h : HeatInputVelocityParent u b q cutoff level S) (hq : q ∈ Ioo b t) :
    AnnularVelocityParent u b t 1 cutoff (Real.sqrt level / (4 * cutoff)) level := by
  refine ⟨q, hq, ownershipInputClusterModes S, ?_⟩
  simpa only [HeatInputVelocityParent, AnnularVelocityTestAt, one_mul, mul_one, Real.sqrt_one] using h

/-- The high input of the charged bundle is a normalized velocity test at
    an earlier event of the assigned queue, including inherited reset hits. -/
theorem SolvesOn.HasTransportHighInputRecord.exists_queueParentBefore
    {T ν α R A b s t payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {D : Finset WaveVector}
    (registry : TransportHeatInputRegistry hu b s R A payment)
    (hrecord : hu.HasTransportHighInputRecord D α R A b t payment (registry.packets : Set OwnershipSpatialSourceIndex))
    (hν : 0 < ν) (hA : 0 < A) (hpayment : 0 < payment) (hb : 0 ≤ b) (ht : t ≤ s) (hs : s < T) :
    let cutoff := transportHeatInputCutoff ν R A payment
    let level := transportHeatInputLevel ν (T - b) R A payment
    ∃ x ∈ registry.queueEvents, x.1.Nonempty ∧ x.2 ∈ Ico b t ∧
      (∀ k ∈ ownershipInputClusterModes x.1, α / 16 ≤ frequencyMagnitude k) ∧
      HeatInputVelocityParent u b x.2 cutoff level x.1 := by
  classical
  intro cutoff level
  obtain ⟨second, Q, hQ, _, hne, hband, w, hw, _, htime⟩ := hrecord
  let S := Q.image (fun z : OwnershipInteractionPacketIndex => if second then z.2.2 else z.2.1)
  have hS : S ⊆ ownershipRegistryInputLabels registry.packets := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    have hzJ : z.2 ∈ registry.packets := (hQ z hz).1
    cases second
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hzJ)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hzJ)
  have htT := ht.trans_lt hs
  have hstart : b ≤ ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 b t := le_max_left _ _
  have hbt := hstart.trans_lt (hw.1.trans hw.2)
  have hlen := sub_pos.mpr (hbt.trans htT)
  have hlevel : 0 < level := by dsimp only [level, transportHeatInputLevel]; positivity
  have hcutoff : 0 < cutoff := (show 0 < 2 * max 1 R from mul_pos (by norm_num)
    (zero_lt_one.trans_le (le_max_left _ _))).trans_le (le_max_left _ _)
  obtain ⟨q, hq, hqEvent, hpower, hprior⟩ : ∃ q ∈ Ico b t, (S, q) ∈ registry.queueEvents ∧
      level ≤ hu.ownershipInputClusterPower S q ∧
      ∀ j ∈ Ico b q, hu.ownershipInputClusterPower S j < hu.ownershipInputClusterPower S q := by
    rcases htime with hreset | ⟨q, hq, hhit, hfirst⟩
    · refine ⟨b, ⟨le_rfl, hbt⟩, ?_, hreset, fun j hj => (hj.2.not_ge hj.1).elim⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hreset⟩, rfl⟩)
    · have hqt : q < t := hq.2.trans_lt hw.2
      have hmem := registry.mem_records_of_first_crossing S hS ⟨hq.1, hqt.le.trans ht⟩ hhit hfirst
      exact ⟨q, ⟨hq.1.le, hqt⟩, Finset.mem_union_left _ hmem, hhit.ge, fun j hj => (hfirst j hj).trans_eq hhit.symm⟩
  have hqT := hq.2.trans htT
  have hupper (k : WaveVector) (hk : k ∈ ownershipInputClusterModes S) := (hband k hk).2
  obtain ⟨v, hv, hsol, hnorm, hpair, hfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
    hb hq.1 hqT (hlevel.trans_le hpower) (mul_pos (by norm_num) hcutoff) S hupper rfl hprior
  exact ⟨(S, q), hqEvent, hne, hq, fun k hk => (hband k hk).1, hupper,
    hpower.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hb.trans hq.1, hqT⟩ S),
    v, hv, hsol, hnorm, (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hpower) (by positivity)).trans hpair, hfirst⟩

set_option maxHeartbeats 1350000 in
theorem SolvesOn.transportVelocityParent_with_crossing_of_reset_gradient
    {T ν b t R scale frontier ρ upperFactor payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hb : b ∈ Ico 0 T) (ht : t < T) (hpayment : 0 < payment)
    (hone : 1 ≤ scale) (hscale : 256 * 360 * (max 1 upperFactor) ^ 3 * (T - b) * (1 + payment / ν) ≤ scale)
    (hfrontier : 0 < frontier) (hR : 0 < R) (hRbound : R ≤ upperFactor * scale ^ 2)
    (hprefix : ∀ D : Finset WaveVector, (∀ k ∈ D, ρ / 16 * Real.sqrt scale ≤ frequencyMagnitude k) →
      (∑ k ∈ D, frequencyMagnitude k ^ 2 * velocityModeEnergy (fun x => u (x, b)) k) < (frontier / 2) / scale ^ 7)
    (D : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex) :
      let A := Real.sqrt (frontier / 2) / R
      let cutoff := transportHeatInputCutoff ν R A payment
      let level := transportHeatInputLevel ν (T - b) R A payment
      hu.HasTransportHighInputRecord D (ρ * Real.sqrt scale) R A b t payment (J : Set OwnershipSpatialSourceIndex) →
      ∃ S ⊆ ownershipRegistryInputLabels J, S.Nonempty ∧ ∃ q ∈ Ioo b t,
        hu.ownershipInputClusterPower S q = level ∧
        (∀ j ∈ Ico b q, hu.ownershipInputClusterPower S j < level) ∧
        (∀ k ∈ ownershipInputClusterModes S, ρ * Real.sqrt scale / 16 ≤ frequencyMagnitude k) ∧
        HeatInputVelocityParent u b q cutoff level S := by
  classical
  intro A cutoff level hrecord
  let C := 256 * 360 * (max 1 upperFactor) ^ 3 * (T - b) * (1 + payment / ν)
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hone
  have hlen : 0 < T - b := sub_pos.mpr hb.2
  have hbudget : 0 < 1 + payment / ν := by positivity
  have hRcap : R ≤ max 1 upperFactor * scale ^ 2 :=
    hRbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hRhat : max 1 R ≤ max 1 upperFactor * scale ^ 2 := by
    apply max_le _ hRcap
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hone)
  let denominator := 256 * 360 * R ^ 2 * max 1 R * (T - b) * (1 + payment / ν)
  have hden₀ : 0 < denominator := by dsimp only [denominator]; positivity
  have hden : denominator ≤ scale ^ 7 := calc
    _ ≤ 256 * 360 * (max 1 upperFactor * scale ^ 2) ^ 2 *
         (max 1 upperFactor * scale ^ 2) * (T - b) * (1 + payment / ν) := by
      dsimp only [denominator]
      gcongr
    _ = C * scale ^ 6 := by dsimp only [C]; ring
    _ ≤ scale * scale ^ 6 := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = _ := by ring
  have hlevel_eq : level = (frontier / 2) / denominator := by
    have hRhat₀ : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
    dsimp only [level, transportHeatInputLevel, A, denominator]
    simp only [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 360 * max 1 R),
      Real.sq_sqrt hlen.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (half_pos hfrontier).le]
    field_simp [hR.ne', hRhat₀.ne', hlen.ne', hbudget.ne']
    ring
  have hlevel₀ : 0 < level := by rw [hlevel_eq]; positivity
  have hlevel : (frontier / 2) / scale ^ 7 ≤ level := by
    rw [hlevel_eq]
    exact div_le_div_of_nonneg_left (half_pos hfrontier).le hden₀ hden
  obtain ⟨second, P, hP, _, hne, hband, w, hw, _, htime⟩ := hrecord
  let S := P.image (fun z => if second then z.2.2 else z.2.1)
  have hS : S ⊆ ownershipRegistryInputLabels J := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    have hzJ : z.2 ∈ J := (hP z hz).1
    cases second
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hzJ)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hzJ)
  have hsmall : hu.ownershipInputClusterPower S b < level := by
    by_contra! hlarge
    have hgrad := hu.ownershipInputClusterPower_le_bandGradient hb S
    have hmin (k : WaveVector) (hk : k ∈ ownershipInputClusterModes S) :
        ρ / 16 * Real.sqrt scale ≤ frequencyMagnitude k := by
      rw [show ρ / 16 * Real.sqrt scale = ρ * Real.sqrt scale / 16 by ring]
      exact (hband k hk).1
    exact (hprefix (ownershipInputClusterModes S) hmin).not_ge (hlevel.trans (hlarge.trans hgrad))
  obtain ⟨q, hq, hhit, hfirst⟩ := htime.resolve_left hsmall.not_ge
  have hqt : q < t := hq.2.trans_lt hw.2
  have hqT : q < T := hqt.trans ht
  have hcutoff : 0 < cutoff := (by
    have hRhat₀ : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
    positivity : 0 < 2 * max 1 R).trans_le (le_max_left _ _)
  have hupper (n : WaveVector) (hn : n ∈ ownershipInputClusterModes S) :
      frequencyMagnitude n ≤ 4 * cutoff := (hband n hn).2
  obtain ⟨v, hv, hsol, hnorm, hpair, hprior⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
    hb.1 hq.1.le hqT hlevel₀ (mul_pos (by norm_num) hcutoff) S hupper hhit hfirst
  have hgrad := hhit.symm.le.trans
    (hu.ownershipInputClusterPower_le_bandGradient ⟨hb.1.trans hq.1.le, hqT⟩ S)
  exact ⟨S, hS, hne, q, ⟨hq.1, hqt⟩, hhit, hfirst, fun k hk => (hband k hk).1,
    hupper, hgrad, v, hv, hsol, hnorm, hpair, hprior⟩

/-- The high input found by the shellwise split crosses strictly after
    the chosen regular prefix on sufficiently large recurrent blocks. -/
theorem SolvesOn.exists_scale_transportVelocityParent_with_crossing_after_prefix
    {T ν r b B charge ρ upperFactor payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hrb : r ≤ b) (hb : b < T)
    (hcharge : 0 < charge) (hρ : 0 < ρ) (hpayment : 0 < payment) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale t R : ℝ}, r < s → s < T → Λ ≤ scale → t < T →
      ∀ cut : ℕ, 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) →
      ∀ registry : RetainedFloorTransportRegistry hu r s (charge / 16 / scale) (cut + 3),
      ∀ D : Finset WaveVector, 0 < R → R ≤ upperFactor * scale ^ 2 →
      let A := Real.sqrt (registry.frontier / 2) / R
      let cutoff := transportHeatInputCutoff ν R A payment
      let level := transportHeatInputLevel ν (T - b) R A payment
      ∀ J : Finset OwnershipSpatialSourceIndex,
      hu.HasTransportHighInputRecord D (ρ * Real.sqrt scale) R A b t payment (J : Set OwnershipSpatialSourceIndex) →
      ∃ S ⊆ ownershipRegistryInputLabels J, S.Nonempty ∧ ∃ q ∈ Ioo b t,
        hu.ownershipInputClusterPower S q = level ∧
        (∀ j ∈ Ico b q, hu.ownershipInputClusterPower S j < level) ∧
        AnnularVelocityParent u b t 1 cutoff (Real.sqrt level / (4 * cutoff)) level := by
  obtain ⟨Λ, hΛ, hprefix⟩ := hu.exists_scale_floorTransportGradient_after_prefix_with_loss
    (B := B) (ρ := ρ / 16) hν hr hb hcharge (div_pos hρ (by norm_num)) 7
  let C := 256 * 360 * (max 1 upperFactor) ^ 3 * (T - b) * (1 + payment / ν)
  refine ⟨max Λ C, hΛ.trans (le_max_left _ _), ?_⟩
  intro s scale t R hrs hs hscale ht cut hcut registry D hR hRbound A cutoff level J hrecord
  have hgrad (P : Finset WaveVector) (hP : ∀ k ∈ P, ρ / 16 * Real.sqrt scale ≤ frequencyMagnitude k) :
      (∑ k ∈ P, frequencyMagnitude k ^ 2 * velocityModeEnergy (fun x => u (x, b)) k) < (registry.frontier / 2) / scale ^ 7 :=
    lt_of_not_ge fun h => (lt_irrefl b) (hprefix hrs hs ((le_max_left _ _).trans hscale) hrb cut hcut registry P hP h)
  obtain ⟨S, hS, hne, q, hq, hhit, hfirst, _, hparent⟩ :=
    hu.transportVelocityParent_with_crossing_of_reset_gradient (ρ := ρ) (upperFactor := upperFactor)
      hν ⟨hr.1.trans hrb, hb⟩ ht hpayment (hΛ.trans ((le_max_left _ _).trans hscale)) ((le_max_right _ _).trans hscale)
      registry.frontier_pos hR hRbound hgrad D J hrecord
  exact ⟨S, hS, hne, q, hq, hhit, hfirst, hparent.toAnnularVelocityParent hq⟩

theorem SolvesOn.exists_scale_transportVelocityParent_after_prefix
    {T ν r b B charge ρ upperFactor payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hrb : r ≤ b) (hb : b < T)
    (hcharge : 0 < charge) (hρ : 0 < ρ) (hpayment : 0 < payment) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale t R : ℝ}, r < s → s < T → Λ ≤ scale → t < T →
      ∀ cut : ℕ, 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) →
      ∀ registry : RetainedFloorTransportRegistry hu r s (charge / 16 / scale) (cut + 3),
      ∀ D : Finset WaveVector, 0 < R → R ≤ upperFactor * scale ^ 2 →
      let A := Real.sqrt (registry.frontier / 2) / R
      let cutoff := transportHeatInputCutoff ν R A payment
      let level := transportHeatInputLevel ν (T - b) R A payment
      hu.HasTransportHighInputRecord D (ρ * Real.sqrt scale) R A b t payment →
      AnnularVelocityParent u b t 1 cutoff (Real.sqrt level / (4 * cutoff)) level := by
  classical
  obtain ⟨Λ, hΛ, h⟩ := hu.exists_scale_transportVelocityParent_with_crossing_after_prefix
    (B := B) (upperFactor := upperFactor) hν hr hrb hb hcharge hρ hpayment
  refine ⟨Λ, hΛ, ?_⟩
  intro s scale t R hrs hs hscale ht cut hcut registry D hR hRbound A cutoff level hrecord
  obtain ⟨second, P, hP, hmass, hinput⟩ := hrecord
  let J := P.image Prod.snd
  have hrecord' : hu.HasTransportHighInputRecord D (ρ * Real.sqrt scale) R A b t payment (J : Set OwnershipSpatialSourceIndex) :=
    ⟨second, P, (fun z hz => ⟨Finset.mem_image_of_mem Prod.snd hz, (hP z hz).2⟩), hmass, hinput⟩
  obtain ⟨_, _, _, _, _, _, _, htest⟩ := h hrs hs hscale ht cut hcut registry D hR hRbound J hrecord'
  exact htest

set_option maxHeartbeats 5500000 in
/-- The terminal queue can use the smooth spatial cutoff at the same
    prescribed Taylor radius and tolerance. Its exact chart is retained. -/
theorem SolvesOn.exists_recurrentBlockBandExit_of_small_tail_with_smooth_taylor_chart
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) :
    ∃ C > (0 : ℝ), ∃ testConstant > (0 : ℝ), ∃ aboveTestConstant > (0 : ℝ),
      ∀ {basePoint : Space} (w : FourierFrontierInterval (T := T) (ν := ν) u basePoint)
      {r scale R floor reset charge : ℝ}, 0 ≤ r → r < w.paid.right → (hscale : 1 ≤ scale) → 0 < R → 0 < charge →
      w.paid.scale ≤ R * scale → 4 * floor ≤ w.parameter ^ 3 →
      scale * highVelocityEnergy (fun x => u (x, r)) floor ≤ reset →
      ∀ seeds : Finset WaveVector, w.output ⊆ seeds → (0 : WaveVector) ∉ seeds →
      (∀ n ∈ seeds, 4 * floor < frequencyMagnitude n ∧ frequencyMagnitude n < 768 * (R * scale)) →
      ∀ m : ℕ, 0 < m →
      ∀ taylorTolerance > (0 : ℝ), taylorTolerance ≤ charge / 32 / scale →
      let detector := fourierFrontierEnergy ν / R / 4
      let B := 3072 * R
      reset + 2 * charge < detector →
      (dissipationMeasure T ν 0 u (Ioo r T)).toReal < ν * (charge / 4) / (C * (B ^ 2 * Real.sqrt B) * Real.sqrt detector) →
      ∃ e : RecurrentBlockBandExit hu r w.paid.right scale B floor charge detector testConstant aboveTestConstant seeds,
        e.taylorTolerance = taylorTolerance ∧
        ∃ hc : ContinuousOn e.taylorChart.center (Icc r w.paid.right),
          e.taylorChart = FloorTaylorChart.of_smooth_center (inv_pos.mpr (zero_lt_one.trans_le hscale))
            e.taylorChart.center hc := by
  classical
  obtain ⟨C, hC, testConstant, htestConstant, aboveTestConstant, haboveTestConstant, hterminal⟩ :=
    hu.exists_rootScale_canonicalTotalWork_payment_or_outside_band_at_terminal_visit (γ := WaveVector) hν hu₀ hmean
  refine ⟨C, hC, testConstant, htestConstant, aboveTestConstant, haboveTestConstant, ?_⟩
  intro basePoint w r scale R floor reset charge hr hrs hscale hR hcharge hupper hfloor hreset
    seeds hterminalSeed hseed₀ hseedBand m hm taylorTolerance htaylorTol htaylorTolLe detector B hgap htail
  have htolerance : 0 < charge / 32 / scale := by positivity
  obtain ⟨K, hK, cover, _, _, hseeds, width, hwidth, N, cutoff, hretainCut, hcutoff, frontier, hfrontier,
    hfrontierEq, J, records, hcard, hrec, ffront, hffront, fJ, frecords, hfcard, hfrec, aboveFloorRegistry, haboveBound,
    floorResidualRegistry, taylorRegistry, chartRegistry, transportRegistry, hmask⟩ :=
    hterminal w hr hrs hscale hR hcharge hupper hfloor hreset m hm (charge / 32 / scale) htolerance
      taylorTolerance htaylorTol hgap
  have hseedShell (n : WaveVector) (hn : n ∈ seeds) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ K := by
    obtain ⟨hlo, hhi⟩ := hseedBand n hn
    obtain ⟨hleft, hright⟩ := mem_periodicDyadicBandModes.mp hk
    apply (hK k).mpr
    refine ⟨lt_of_not_ge fun h => ?_, by linarith only [hlo, hright], ?_⟩
    · rw [periodicDyadicBandModes_eq_empty_of_nonpos h] at hk
      exact Finset.notMem_empty n hk
    · rw [show B * scale = 4 * (768 * (R * scale)) by dsimp only [B]; ring]
      exact mul_le_mul_of_nonneg_left (hleft.trans hhi).le (by norm_num)
  obtain ⟨E, hEseed, hE₀, hER, hKE, _⟩ := exists_retainedTransition_padded_section K (cutoff + 3) seeds hseed₀
  obtain ⟨Epad, hpadReg, _, hEpadReflect, hpadBands, hrun⟩ := hmask E (hterminalSeed.trans hEseed) hE₀ hER hKE
  let base (k : ℤ) := seeds.filter (fun n => n ∈ periodicDyadicBandModes k)
  let Ω (_ : ℤ) (n : WaveVector) : Set (PacketTorus × WaveVector) := {(torusPoint basePoint, n)}
  have hbase (k : ℤ) (hk : k ∈ cover) : (base k).Nonempty := by
    obtain ⟨n, hn, hk'⟩ := hseeds k hk
    exact ⟨n, Finset.mem_filter.mpr ⟨hterminalSeed hn, hk'⟩⟩
  let s := w.paid.right
  let M := max 0 floor
  have hclock : MapsTo (physicalTime (↑(1 : ℝˣ)) 0) (Icc r s) (Ico 0 T) := by
    intro t ht
    simpa [physicalTime] using (show t ∈ Ico 0 T from ⟨hr.trans ht.1, ht.2.trans_lt w.paid.rightLtTerminal⟩)
  obtain ⟨center, frame, _, hframe, hchart, hchartDet⟩ := hu.exists_periodicLowFrequency_affineChart_on_window
    (M := max 1 M) hν.le (le_max_left 1 M) hrs.le (1 : ℝˣ) hclock basePoint
  have hcutVelocity (v : Space → Space) : periodicLowFrequencyVelocity (max 1 M) v = periodicLowFrequencyVelocity M v := by
    funext x j
    simp only [periodicLowFrequencyVelocity, annularCutoffModes_max_one]
  have hflow : SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, t)))
      1 center frame (Icc r s) := by
    simpa [physicalTime, hcutVelocity] using hchart
  have hc : ContinuousOn center (Icc r s) := fun t ht => (hflow t ht).1.continuousWithinAt
  let chart := FloorTaylorChart.of_smooth_center (inv_pos.mpr (zero_lt_one.trans_le hscale)) center hc
  obtain ⟨A, hA, hfirst⟩ := hrun base hbase Ω (fun k hk j hj => Set.singleton_nonempty _) chart
  obtain ⟨q, hq, hpay | ⟨hexit, hvelocity, test, hwork, hcore, hreflect, hprefix, habove,
    ⟨taylorActive, _, ⟨htransport, hunmarkedTransport, hmarkedLocalization⟩, hlow⟩, hfwork⟩⟩ :=
    hfirst A le_rfl ∅ (Finset.empty_subset _)
  · let μ := dissipationMeasure T ν 0 u
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
    have hsub : Ioc r q ⊆ Ioo r T := fun _ ht => ⟨ht.1, ht.2.trans_lt (hq.2.trans w.paid.rightLtTerminal)⟩
    exact (htail.not_ge (hpay.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)))).elim
  · refine ⟨{
      time := q
      time_mem := hq
      scale_ge_one := hscale
      charge_pos := hcharge
      shells := K
      shell_range := hK
      seed_shells := hseedShell
      width := width
      width_ge_one := hwidth
      cutoff := cutoff
      cutoff_covers_band := hretainCut
      cutoff_bound := hcutoff
      frontier := frontier
      frontier_pos := hfrontier
      frontier_eq := hfrontierEq
      labels := ownershipRegistryInputLabels J
      records := records
      records_card := hcard
      records_first := hrec
      retainedInputs := _
      earlier_input := hexit
      velocityTest := hvelocity
      floorFrontier := ffront
      floor_frontier_pos := hffront
      floorLabels := ownershipRegistryInputLabels fJ
      floorRecords := frecords
      floor_records_card := hfcard
      floor_records_first := hfrec
      aboveFloorRegistry := aboveFloorRegistry
      above_floor_bound := haboveBound
      floorResidualRegistry := floorResidualRegistry
      transportRegistry := transportRegistry
      taylorTolerance := taylorTolerance
      taylorTolerance_pos := htaylorTol
      taylorTolerance_le := htaylorTolLe
      taylorRegistry := taylorRegistry
      chartRegistry := chartRegistry
      taylorChart := chart
      taylorFrame := frame
      taylor_frame_eq := hframe
      taylor_chart_eq := hflow
      taylor_frame_det := fun t ht => (hchartDet t ht).1
      taylorActive := taylorActive
      sectionModes := Epad
      seeds_in_section := hEseed.trans (Finset.subset_union_left.trans hpadReg)
      section_padded := hpadBands
      section_reflect := hEpadReflect
      transition := test
      mask_reflect := hreflect
      transition_charge := hwork
      prefix_energy := hprefix
      amplitude := A
      amplitude_nonneg := hA
      core_deficit := hcore
      above_floor_route := habove
      transport_route := htransport
      transport_unmarked_route := hunmarkedTransport
      transport_marked_localization := hmarkedLocalization
      taylor_route := fun hsecond => (hlow hsecond).1
      chart_route := fun hsecond => (hlow hsecond).2
      floor_residual_route := fun h => (hfwork h).1
      floor_route := fun h => (hfwork h).2
    }, rfl, hc, rfl⟩

/-- Instantiate the terminal queue with the Fourier seeds and the prescribed
    Taylor tolerance. A tail below the fixed payment forces the band exit. -/
theorem SolvesOn.exists_recurrentBlockBandExit_of_small_tail_with_taylor_tolerance
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) :
    ∃ C > (0 : ℝ), ∃ testConstant > (0 : ℝ), ∃ aboveTestConstant > (0 : ℝ),
      ∀ {basePoint : Space} (w : FourierFrontierInterval (T := T) (ν := ν) u basePoint)
      {r scale R floor reset charge : ℝ}, 0 ≤ r → r < w.paid.right → 1 ≤ scale → 0 < R → 0 < charge →
      w.paid.scale ≤ R * scale → 4 * floor ≤ w.parameter ^ 3 →
      scale * highVelocityEnergy (fun x => u (x, r)) floor ≤ reset →
      ∀ seeds : Finset WaveVector, w.output ⊆ seeds → (0 : WaveVector) ∉ seeds →
      (∀ n ∈ seeds, 4 * floor < frequencyMagnitude n ∧ frequencyMagnitude n < 768 * (R * scale)) →
      ∀ m : ℕ, 0 < m →
      ∀ taylorTolerance > (0 : ℝ), taylorTolerance ≤ charge / 32 / scale →
      let detector := fourierFrontierEnergy ν / R / 4
      let B := 3072 * R
      reset + 2 * charge < detector →
      (dissipationMeasure T ν 0 u (Ioo r T)).toReal < ν * (charge / 4) / (C * (B ^ 2 * Real.sqrt B) * Real.sqrt detector) →
      ∃ e : RecurrentBlockBandExit hu r w.paid.right scale B floor charge detector testConstant aboveTestConstant seeds,
        e.taylorTolerance = taylorTolerance := by
  obtain ⟨C, hC, testConstant, htestConstant, aboveTestConstant, haboveTestConstant, hExit⟩ :=
    hu.exists_recurrentBlockBandExit_of_small_tail_with_smooth_taylor_chart hν hu₀ hmean
  refine ⟨C, hC, testConstant, htestConstant, aboveTestConstant, haboveTestConstant, ?_⟩
  intro basePoint w r scale R floor reset charge hr hrs hscale hR hcharge hupper hfloor hreset
    seeds hseed hseed₀ hseedBand m hm tolerance htol htolLe detector B hgap htail
  obtain ⟨e, he, _⟩ := hExit w hr hrs hscale hR hcharge hupper hfloor hreset seeds hseed hseed₀
    hseedBand m hm tolerance htol htolLe hgap htail
  exact ⟨e, he⟩

/-- The auxiliary input mask includes the seed traces, the finite low
    input cut, and the canonical traces of the active registry. -/
noncomputable def RecurrentBlockBandExit.floorInputHullMask
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (basePoint : Space) (K : Finset ℤ) (A : ℝ) : PeriodicFramePhase → ℝ :=
  let S := K.image Int.toNat
  let low := (retainedRegistryInputModes (e.cutoff + 3) e.sectionModes).filter (fun n => frequencyMagnitude n ≤ max 0 floor)
  let base (k : ℤ) := (seeds ∪ low).filter (fun n => n ∈ periodicDyadicBandModes k)
  let Ω (_ : ℤ) (n : WaveVector) : Set (PacketTorus × WaveVector) := {(torusPoint basePoint, n)}
  let H := floorTaylorCanonicalHull S e.width base floorTaylorEventPacketSeed e.taylorActive e.taylorActive
  let ρ := periodicDyadicTraceCollar (zero_lt_one.trans_le e.width_ge_one)
    (floorTaylorCanonicalTraceSets S e.width Ω floorTaylorEventPacketSeed)
  periodicPairedSoftUnionMask K H ρ A e.width

theorem RecurrentBlockBandExit.floorInputHullMask_supported
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (basePoint : Space) (K : Finset ℤ) (A : ℝ) :
    ∀ k ∉ K, ∀ z : PacketTorus × WaveVector, e.floorInputHullMask basePoint K A (k, z) = 0 :=
  fun _ hk _ => if_neg hk

theorem RecurrentBlockBandExit.floorInputHullMask_reflect
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (basePoint : Space) (K : Finset ℤ) (A : ℝ) :
    ∀ k x n, e.floorInputHullMask basePoint K A (k, (x, -n)) = e.floorInputHullMask basePoint K A (k, (x, n)) :=
  periodicPairedSoftUnionMask_reflect K _ _ A e.width

/-- The padded exit supplies every band needed by its marked packets.
    Adding the input traces below the floor gives the prescribed error
    on every subinterval and gives the exact convection balance for the
    same patched hull. -/
theorem RecurrentBlockBandExit.exists_floorInputHullMask_localization_error
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (basePoint : Space) (hν : 0 < ν) {ε : ℝ} (hε : 0 < ε) :
    let M := max 0 floor
    let J := e.chartRegistry.packets
    let marks := floorTaylorQueueMarks e.taylorActive
    ∃ K : Finset ℤ, e.shells ⊆ K ∧ ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀,
      let auxiliary := e.floorInputHullMask basePoint K A
      ∃ hb : Measurable auxiliary, ∃ hb₁ : ∀ z, |auxiliary z| ≤ 1,
      e.transition.FloorLowLowPatchedBalance hu M auxiliary hb hb₁ J marks ∧
      (∀ {l q : ℝ}, 0 ≤ l → l ≤ q → q < T →
        ν * |e.transition.floorLowLowWork hu M l q -
          e.transition.floorLowLowLocalizedWork hu M auxiliary hb hb₁ l q| ≤
            ε * (dissipationMeasure T ν 0 u (Ioc l q)).toReal) ∧
      ∀ {l q : ℝ}, 0 ≤ l → l ≤ q → q < T →
        ν * |e.transition.floorLowLowBandMarkedWork hu M J marks l q -
          e.transition.floorLowLowLocalizedMarkedWork hu M J marks (periodicFloorPatchedMask M e.transition.mask auxiliary)
            (periodicFloorPatchedMask_measurable M e.transition.maskMeasurable hb)
            (periodicFloorPatchedMask_abs_le_one M e.transition.maskBound hb₁) l q| ≤
          ε * (dissipationMeasure T ν 0 u (Ioc l q)).toReal := by
  classical
  intro M J marks
  obtain ⟨K, hsub, hK, hcover⟩ := retainedRegistryInputModes_exists_padded_band_cover (e.cutoff + 3)
    e.transition.sectionCovered e.section_padded
  let low := (retainedRegistryInputModes (e.cutoff + 3) e.sectionModes).filter (fun n => frequencyMagnitude n ≤ M)
  let base (k : ℤ) := (seeds ∪ low).filter (fun n => n ∈ periodicDyadicBandModes k)
  let Ω (_ : ℤ) (n : WaveVector) : Set (PacketTorus × WaveVector) := {(torusPoint basePoint, n)}
  let selected := marks ∩ bandAdmittedLabels (ownershipRegistryInputLabels J) K low
  have hpairs : ownershipMarkedInputPairs J selected = ownershipMarkedInputPairs J marks := by
    ext z
    simp only [ownershipMarkedInputPairs, Finset.mem_filter]
    refine ⟨fun ⟨hz, hz₀, hz₁⟩ => ⟨hz, (Finset.mem_inter.mp hz₀).1, (Finset.mem_inter.mp hz₁).1⟩, ?_⟩
    rintro ⟨hz, hz₀, hz₁⟩
    have hadmit (j : OwnershipInputPacketIndex) (hj : j ∈ ownershipRegistryInputLabels J) :
        j ∈ bandAdmittedLabels (ownershipRegistryInputLabels J) K low :=
      Finset.mem_filter.mpr ⟨hj, fun n hn k hk => hcover n (Finset.mem_filter.mp (Finset.mem_inter.mp hn).1).1 k hk⟩
    exact ⟨hz, Finset.mem_inter.mpr ⟨hz₀, hadmit z.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz))⟩,
      Finset.mem_inter.mpr ⟨hz₁, hadmit z.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz))⟩⟩
  have hKM (k : ℤ) (hk : k ∈ e.shells) : M ≤ periodicDyadicScale k :=
    max_le (periodicDyadicScale_pos k).le ((e.shell_range k).mp hk).2.1
  obtain ⟨A₀, hA₀, herror⟩ := hu.exists_canonical_floorLowLowMarkedWork_localization_error hν e.transition
    hKM hK J e.taylorActive base Ω (fun _ _ _ _ => Set.singleton_nonempty _) (zero_lt_one.trans_le e.width_ge_one) hε
  let S := K.image Int.toNat
  let H := floorTaylorCanonicalHull S e.width base floorTaylorEventPacketSeed e.taylorActive e.taylorActive
  let ρ := periodicDyadicTraceCollar (zero_lt_one.trans_le e.width_ge_one)
    (floorTaylorCanonicalTraceSets S e.width Ω floorTaylorEventPacketSeed)
  have hρ (k : ℤ) (hk : k ∈ K) (p : WaveVector ⊕ FloorTaylorEvent) (hp : p ∈ H k) : Measurable (ρ k p) :=
    periodicTraceCollar_measurable (periodicDyadicScale_pos k) (zero_lt_one.trans_le e.width_ge_one)
      (floorTaylorCanonicalTraceSets_nonempty K S e.width base Ω (fun _ _ _ _ => Set.singleton_nonempty _)
        floorTaylorEventPacketSeed e.taylorActive e.taylorActive k hk p hp)
  have htrace (n : WaveVector) (hn : n ∈ low) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ K ∧ (H k).Nonempty := by
    refine ⟨hcover n (Finset.mem_filter.mp hn).1 k hk, Sum.inl n, ?_⟩
    have hb : n ∈ base k := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hn, hk⟩
    letI : DecidableEq (WaveVector ⊕ FloorTaylorEvent) := Classical.decEq _
    letI : DecidableEq FloorTaylorEvent := Classical.decEq _
    change Sum.inl n ∈ ((base k).map ⟨Sum.inl, Sum.inl_injective⟩) ∪ _
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨n, hb, rfl⟩)
  obtain ⟨A₁, hA₁, hwhole⟩ := hu.exists_pairedSoftUnion_floorLowLowWork_localization_error hν e.transition H ρ hρ htrace hε
  refine ⟨K, hsub, max A₀ A₁, hA₀.trans (le_max_left _ _), fun A hA => ?_⟩
  obtain ⟨hb, hb₁, hbound⟩ := herror A ((le_max_left _ _).trans hA) e.taylorActive Finset.Subset.rfl
  refine ⟨hb, hb₁, e.transition.floorLowLowLocalizedMarkedWork_recombination hu hsub e.section_reflect
    e.mask_reflect (e.floorInputHullMask basePoint K A) hb hb₁ (e.floorInputHullMask_supported basePoint K A)
    (e.floorInputHullMask_reflect basePoint K A) J marks, hwhole A ((le_max_right _ _).trans hA) hb₁, ?_⟩
  intro l q hl hlq hq
  have h := hbound hl hlq hq
  change ν * |e.transition.floorLowLowBandMarkedWork hu M J selected l q -
    e.transition.floorLowLowLocalizedMarkedWork hu M J selected (e.floorInputHullMask basePoint K A) hb hb₁ l q| ≤ _ at h
  have hraw : ν * |e.transition.floorLowLowBandMarkedWork hu M J marks l q -
      e.transition.floorLowLowLocalizedMarkedWork hu M J marks (e.floorInputHullMask basePoint K A) hb hb₁ l q| ≤
      ε * (dissipationMeasure T ν 0 u (Ioc l q)).toReal := by
    simpa only [PeriodicRetainedTransitionTest.floorLowLowBandMarkedWork,
      PeriodicRetainedTransitionTest.floorLowLowLocalizedMarkedWork, hpairs] using h
  rw [← e.transition.floorLowLowLocalizedMarkedWork_eq_patched hu hsub
    (e.floorInputHullMask basePoint K A) hb hb₁ (e.floorInputHullMask_supported basePoint K A) J marks]
  exact hraw

/-- The calibrated band exit with the default Taylor allowance. -/
theorem SolvesOn.exists_recurrentBlockBandExit_of_small_tail
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) :
    ∃ C > (0 : ℝ), ∃ testConstant > (0 : ℝ), ∃ aboveTestConstant > (0 : ℝ),
      ∀ {basePoint : Space} (w : FourierFrontierInterval (T := T) (ν := ν) u basePoint)
      {r scale R floor reset charge : ℝ}, 0 ≤ r → r < w.paid.right → 1 ≤ scale → 0 < R → 0 < charge →
      w.paid.scale ≤ R * scale → 4 * floor ≤ w.parameter ^ 3 →
      scale * highVelocityEnergy (fun x => u (x, r)) floor ≤ reset →
      ∀ seeds : Finset WaveVector, w.output ⊆ seeds → (0 : WaveVector) ∉ seeds →
      (∀ n ∈ seeds, 4 * floor < frequencyMagnitude n ∧ frequencyMagnitude n < 768 * (R * scale)) →
      ∀ m : ℕ, 0 < m →
      let detector := fourierFrontierEnergy ν / R / 4
      let B := 3072 * R
      reset + 2 * charge < detector →
      (dissipationMeasure T ν 0 u (Ioo r T)).toReal < ν * (charge / 4) / (C * (B ^ 2 * Real.sqrt B) * Real.sqrt detector) →
      Nonempty (RecurrentBlockBandExit hu r w.paid.right scale B floor charge detector testConstant aboveTestConstant seeds) := by
  obtain ⟨C, hC, testConstant, htest, aboveTestConstant, habove, hrun⟩ :=
    hu.exists_recurrentBlockBandExit_of_small_tail_with_taylor_tolerance hν hu₀ hmean
  refine ⟨C, hC, testConstant, htest, aboveTestConstant, habove, ?_⟩
  intro basePoint w r scale R floor reset charge hr hrs hscale hR hcharge hupper hfloor hreset
    seeds hterminalSeed hseed₀ hseedBand m hm detector B hgap htail
  obtain ⟨e, _⟩ := hrun w hr hrs hscale hR hcharge hupper hfloor hreset seeds hterminalSeed hseed₀ hseedBand
    m hm (charge / 32 / scale) (by positivity) le_rfl hgap htail
  exact ⟨e⟩

private theorem sqrt_le_recurrent_floor_power {scale : ℝ} (hscale : 1 ≤ scale) :
    Real.sqrt scale ≤ scale ^ (5 / 9 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hscale (by norm_num)

private theorem recurrent_floor_eq_rpow_mul {scale : ℝ} (hscale : 0 ≤ scale) :
    max 0 (scale ^ (5 / 9 : ℝ) / 4) = (1 / 4 : ℝ) * scale ^ (5 / 9 : ℝ) := by
  rw [max_eq_right (by positivity)]
  ring

private theorem one_le_recurrent_floor_of_scale_ge16 {scale : ℝ} (hscale : 16 ≤ scale) :
    1 ≤ max 0 (scale ^ (5 / 9 : ℝ) / 4) := by
  have hsqrt : 4 ≤ Real.sqrt scale := by
    calc
      _ = Real.sqrt 16 := by norm_num
      _ ≤ _ := Real.sqrt_le_sqrt hscale
  refine ((le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr ?_).trans (le_max_right _ _)
  rw [one_mul]
  exact hsqrt.trans (sqrt_le_recurrent_floor_power ((by norm_num : (1 : ℝ) ≤ 16).trans hscale))

private theorem recurrent_scale_div_floor_sq {scale : ℝ} (hscale : 0 < scale) :
    scale / (max 0 (scale ^ (5 / 9 : ℝ) / 4)) ^ 2 = 16 * scale ^ (-(1 / 9 : ℝ)) := by
  let M := max 0 (scale ^ (5 / 9 : ℝ) / 4)
  have hM : 0 < M := lt_max_of_lt_right (by positivity)
  have hMsq : M ^ 2 = (1 / 16 : ℝ) * scale ^ (10 / 9 : ℝ) := by
    rw [show M = (1 / 4 : ℝ) * scale ^ (5 / 9 : ℝ) from recurrent_floor_eq_rpow_mul hscale.le,
      mul_pow, ← Real.rpow_natCast (scale ^ (5 / 9 : ℝ)) 2, ← Real.rpow_mul hscale.le]
    norm_num
  change scale / M ^ 2 = _
  apply (div_eq_iff (pow_pos hM 2).ne').mpr
  rw [hMsq, show 16 * scale ^ (-(1 / 9 : ℝ)) * ((1 / 16 : ℝ) * scale ^ (10 / 9 : ℝ)) =
    scale ^ (-(1 / 9 : ℝ)) * scale ^ (10 / 9 : ℝ) by ring, ← Real.rpow_add hscale]
  norm_num

private theorem recurrent_floor_cube_le_sq {scale : ℝ} (hscale : 1 ≤ scale) :
    (max 0 (scale ^ (5 / 9 : ℝ) / 4)) ^ (3 : ℕ) ≤ scale ^ (2 : ℕ) := by
  have hfloor : 0 ≤ scale ^ (5 / 9 : ℝ) / 4 := by positivity
  rw [max_eq_right hfloor]
  calc
    _ ≤ (scale ^ (5 / 9 : ℝ)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hfloor (div_le_self (by positivity) (by norm_num)) 3
    _ = scale ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hscale)]
      norm_num
    _ ≤ _ := by
      rw [← Real.rpow_natCast scale 2]
      exact Real.rpow_le_rpow_of_exponent_le hscale (by norm_num)

private theorem SolvesOn.exists_high_bandEnergy_decay_on_prefix {T ν b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hb : b < T) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc 0 b, ∀ {M : ℝ}, 0 < M → ∀ D : Finset WaveVector,
      (∀ n ∈ D, M ≤ frequencyMagnitude n) →
      M ^ (2 * m + 2) * (∑ n ∈ D, velocityModeEnergy (fun x => u (x, t)) n) ≤ C := by
  obtain ⟨C, hC, htail⟩ := hu.exists_high_bandGradient_decay_on_prefix hb m
  refine ⟨C, hC, fun t ht M hM D hD => ?_⟩
  rw [pow_add, mul_assoc, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) (pow_nonneg hM.le _)).trans
    (htail t ht hM D hD)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM.le (hD n hn) 2) (velocityModeEnergy_nonneg _ _)

/-- Smoothness on a fixed regular prefix makes the root-normalized marked
    two-low work small on every subinterval of that prefix. -/
theorem SolvesOn.eventually_floorLowLowBandMarkedWork_small_on_prefix
    {T ν r B charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r)
    {root finish : ℕ → ℝ} {seed : ℕ → Finset WaveVector}
    (hroot : Tendsto root atTop atTop) (hfinish : ∀ n, finish n < T)
    (exits : ∀ n, RecurrentBlockBandExit hu r (finish n) (root n) B
      (root n ^ (5 / 9 : ℝ) / 4) charge detector testConstant aboveTestConstant (seed n))
    {b : ℝ} (hb : b < T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, let e := exits n
      let M := max 0 (root n ^ (5 / 9 : ℝ) / 4)
      ∀ {a q : ℝ}, r ≤ a → a ≤ q → q ≤ e.time → q ≤ b →
        root n * |e.transition.floorLowLowBandMarkedWork hu M e.chartRegistry.packets
          (floorTaylorQueueMarks e.taylorActive) a q| ≤ ε := by
  obtain ⟨C, hC, hwork⟩ := hu.exists_floorLowLowWork_dissipation_bound hν
  obtain ⟨U, hU, htail⟩ := hu.exists_high_bandEnergy_decay_on_prefix hb 5
  let A := 1 + Real.sqrt U
  have hA : 0 < A := by dsimp only [A]; positivity
  have hUle : U ≤ A ^ 2 := by
    dsimp only [A]
    nlinarith only [Real.sq_sqrt hU, Real.sqrt_nonneg U]
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  let budget := (μ (Ioo r T)).toReal
  let coefficient := 16 * C * A * budget
  have hlim : Tendsto (fun n => coefficient * root n ^ (-(1 / 9 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp hroot).const_mul coefficient
  have hsmall := (tendsto_order.mp hlim).2 _ (mul_pos hν hε)
  filter_upwards [tendsto_atTop.mp hroot (16 : ℝ), hsmall] with n hn hsmalln
  intro e M a q ha haq hqe hqb
  have hroot₀ : 0 < root n := zero_lt_one.trans_le e.scale_ge_one
  have hM : 1 ≤ M := one_le_recurrent_floor_of_scale_ge16 hn
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hKM (k : ℤ) (hk : k ∈ e.shells) : M ≤ periodicDyadicScale k :=
    max_le (periodicDyadicScale_pos k).le ((e.shell_range k).mp hk).2.1
  let η := A / M ^ 6
  have hη : 0 < η := div_pos hA (pow_pos hM₀ _)
  let D := (retainedRegistryInputModes (e.cutoff + 3) e.sectionModes).filter
    (fun j => M < frequencyMagnitude j ∧ frequencyMagnitude j ≤ 64 * M)
  have henergy (t : ℝ) (ht : t ∈ Icc a q) : e.transition.floorReceiverEnergy M u t ≤ η ^ 2 := by
    let E (j : WaveVector) := velocityModeEnergy (fun x => u (x, t)) j
    have hsum : M ^ 12 * (∑ j ∈ D, E j) ≤ U :=
      htail t ⟨hr.trans (ha.trans ht.1), ht.2.trans hqb⟩ hM₀ D fun j hj => (Finset.mem_filter.mp hj).2.1.le
    change (∑ j ∈ D, E j) ≤ (A / M ^ 6) ^ 2
    rw [div_pow, ← pow_mul]
    exact (le_div_iff₀ (pow_pos hM₀ _)).mpr ((mul_comm _ _).le.trans (hsum.trans hUle))
  have hqT : q < T := hqe.trans_lt (e.time_mem.2.trans (hfinish n))
  have hwork := (hwork e.transition hM hKM e.chartRegistry.packets (floorTaylorQueueMarks e.taylorActive)
    (hr.trans ha) haq hqT hη henergy).1
  have hpay : (μ (Ioc a q)).toReal ≤ budget :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans_lt hqT⟩))
  have hsqrt : Real.sqrt M ≤ M := (Real.sqrt_le_left hM₀.le).mpr
    (by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hM hM₀.le)
  have hscale : root n / M ^ 2 = 16 * root n ^ (-(1 / 9 : ℝ)) := recurrent_scale_div_floor_sq hroot₀
  apply le_of_mul_le_mul_left _ hν
  calc
    _ = root n * (ν * |e.transition.floorLowLowBandMarkedWork hu M e.chartRegistry.packets
          (floorTaylorQueueMarks e.taylorActive) a q|) := by ring
    _ ≤ root n * (C * (M ^ 3 * Real.sqrt M) * η * (μ (Ioc a q)).toReal) :=
      mul_le_mul_of_nonneg_left hwork hroot₀.le
    _ ≤ root n * (C * (M ^ 3 * M) * η * budget) := by gcongr
    _ = C * A * budget * (root n / M ^ 2) := by dsimp only [η]; field_simp [hM₀.ne']
    _ = coefficient * root n ^ (-(1 / 9 : ℝ)) := by rw [hscale]; dsimp only [coefficient]; ring
    _ ≤ _ := hsmalln.le

/-- The full physical receiver annulus is fixed by the floor, before the
    Fourier section, spatial mask or packet marks are chosen. -/
noncomputable def periodicFloorReceiverModes (M : ℝ) : Finset WaveVector :=
  (annularCutoffModes (64 * M)).filter fun k => M < frequencyMagnitude k

/-- Physical energy in the whole receiver annulus, before the section or
    spatial mask of a signed test is chosen. -/
noncomputable def periodicFloorReceiverEnergy (M : ℝ) (u : Velocity) (t : ℝ) : ℝ :=
  ∑ k ∈ periodicFloorReceiverModes M, velocityModeEnergy (fun x => u (x, t)) k

theorem SolvesOn.continuousOn_periodicFloorReceiverEnergy
    {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hs : s < T) (M : ℝ) :
    ContinuousOn (periodicFloorReceiverEnergy M u) (Icc r s) := by
  unfold periodicFloorReceiverEnergy
  apply continuousOn_finset_sum
  intro k _
  unfold velocityModeEnergy
  apply continuousOn_finset_sum
  intro i _
  exact ((continuous_apply i).comp_continuousOn
    ((hu.continuousOn_velocityFourierCoeff hs k).mono (Icc_subset_Icc_left hr))).norm.pow 2

theorem PeriodicRetainedTransitionTest.floorReceiverEnergy_le_physical
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (t : ℝ) :
    test.floorReceiverEnergy M u t ≤ periodicFloorReceiverEnergy M u t := by
  apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => velocityModeEnergy_nonneg _ k)
  intro k hk
  obtain ⟨hretained, hlo, hhi⟩ := Finset.mem_filter.mp hk
  have hkE := (Finset.mem_filter.mp hretained).1
  exact Finset.mem_filter.mpr ⟨mem_annularCutoffModes.mpr ⟨fun h => test.zeroNotMem (h ▸ hkE), hhi⟩, hlo⟩

/-- Choose the input ratio before testing the heat window, so that the
    high-input contribution would spend the prescribed physical amount. -/
noncomputable def floorReceiverInputRatio (ν M η payment : ℝ) : ℝ :=
  let d := Real.sqrt M * η / 2
  max 128 (Real.sqrt (payment * (288 * 64 * Real.sqrt ((5 * 64) ^ 3)) * M / (ν * d)))

/-- Both input slots of the charged cutoff packets supply a finite register
    with its own lower reset and first-hit times in the heat window. -/
def SolvesOn.HasFloorReceiverInputRecord
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M η r t payment : ℝ) : Prop :=
  let δ := Real.sqrt M * η
  let a := ownershipHeatWindowStart ν 1 δ δ M r t
  let len := ownershipHeatWindowLength ν 1 δ δ
  let cutoff := floorReceiverInputRatio ν M η payment * M
  let d := (δ / 2) / 2 / (2 * (Real.sqrt (360 * 64) * Real.sqrt len))
  let frontier := (M * (d / (4 * Real.sqrt len))) / 2
  ∃ U : Finset OwnershipInputPacketIndex, U.Nonempty ∧
    (∀ j ∈ U, (ownershipInputPacketModes j ∩ annularCutoffModes cutoff).Nonempty) ∧
    (∀ k ∈ ownershipInputClusterModes U, frequencyMagnitude k ≤ 4 * cutoff) ∧
    ∃ records : Finset FloorTaylorEvent, records.card ≤ 2 ^ U.card ∧
      (∀ e ∈ records, e.1 ⊆ U ∧ e.2 ∈ Ioc a t ∧ hu.ownershipInputClusterPower e.1 e.2 = frontier ∧
        ∀ v ∈ Ico a e.2, hu.ownershipInputClusterPower e.1 v < frontier) ∧
      let events := floorTaylorQueueEvents U records a frontier (fun P => hu.ownershipInputClusterPower P a)
      ∀ shells : Finset ℤ,
        let D := annularCutoffModes cutoff
        let admitted := bandAdmittedLabels U shells D
        (∃ e ∈ events, e.1.Nonempty ∧ e.1 ⊆ admitted ∧ e.2 ∈ Ico a t ∧
          frontier ≤ hu.ownershipInputClusterPower e.1 e.2 ∧
          (∀ active : Finset FloorTaylorEvent, e.1 ⊆ floorTaylorQueueMarks active ∨
            e ∉ active ∧ (floorTaylorQueueMarks active).card < (floorTaylorQueueMarks (insert e active)).card) ∧
          (∀ {γ : Type} (width : ℝ) (base : ℤ → Finset γ) (allEvents active : Finset FloorTaylorEvent),
            events ⊆ allEvents → active ⊆ allEvents →
            let H := floorTaylorCanonicalHull (shells.image Int.toNat) width base floorTaylorEventPacketSeed
              allEvents (insert e active)
            ∀ j ∈ e.1, ∀ n ∈ D ∩ ownershipInputPacketModes j,
              ∀ k, n ∈ periodicDyadicBandModes k → k ∈ shells ∧ (H k).Nonempty)) ∨
        EarlierUnadmittedInputEvent U admitted records (fun P => hu.ownershipInputClusterPower P a) D a frontier t

set_option maxHeartbeats 900000 in
private theorem SolvesOn.floorReceiver_heat_payment_or_input_record
    {T ν M η r t payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hM : 1 ≤ M) (hη : 0 < η) (hr : 0 ≤ r) (hrt : r < t) (ht : t < T) (hpayment : 0 < payment)
    (v : WaveVector → ComplexVelocity)
    (hsol : ∀ k ∈ periodicFloorReceiverModes M, waveDot k (v k) = 0)
    (hv : M ^ 3 * (∑ k ∈ periodicFloorReceiverModes M, ‖v k‖ ^ 2) ≤ 1) :
    let D := periodicFloorReceiverModes M
    let δ := Real.sqrt M * η
    let a := ownershipHeatWindowStart ν 1 δ δ M r t
    let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
    let z (q : ℝ) (k : WaveVector) := heatFactor ν (t - q) k • v k
    δ / 2 ≤ M ^ 2 * ‖∫ q in Ioc a t, periodicBandPairing D (z q) (fullProjectedConvection (c q) (c q))‖ →
    payment ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal ∨ hu.HasFloorReceiverInputRecord M η r t payment := by
  classical
  intro D δ a c z hcharge
  let len := ownershipHeatWindowLength ν 1 δ δ
  let ratio := floorReceiverInputRatio ν M η payment
  let K := Real.sqrt ((5 * 64) ^ 3)
  let C := 288 * 64 * K
  have hM₀ := zero_lt_one.trans_le hM
  have hδ : 0 < δ := mul_pos (Real.sqrt_pos.mpr hM₀) hη
  have hlen : 0 < len := ownershipHeatWindowLength_pos hν zero_lt_one
  have hC : 0 < C := by dsimp only [C, K]; positivity
  obtain ⟨ha, hat, hlen'⟩ := ownershipHeatWindowStart_bounds (A := δ) (M := δ) hν zero_lt_one hM₀ hrt
  have hwidth : M ^ 2 * (t - a) ≤ len := by
    change M ^ 2 * (t - t) - M ^ 2 * (a - t) ≤ len at hlen'
    linarith only [hlen']
  have hhi (k : WaveVector) (hk : k ∈ D) : frequencyMagnitude k ≤ 64 * M :=
    (mem_annularCutoffModes.mp (Finset.mem_filter.mp hk).1).2
  have hD₀ : 0 ∉ D := fun h => (mem_annularCutoffModes.mp (Finset.mem_filter.mp h).1).1 rfl
  have hratio : 2 * (64 : ℝ) ≤ ratio := by
    calc
      _ = (128 : ℝ) := by norm_num
      _ ≤ _ := le_max_left _ _
  have hp : payment ≤ (ν * (δ / 2) * ratio ^ 2 / C) * M⁻¹ := by
    let x := payment * C * M / (ν * (δ / 2))
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    have hratio' : Real.sqrt x ≤ ratio := le_max_right _ _
    have hsquare := pow_le_pow_left₀ (Real.sqrt_nonneg x) hratio' 2
    rw [Real.sq_sqrt hx] at hsquare
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hM₀).mpr
    apply (le_div_iff₀ hC).mpr
    calc
      _ = payment * C * M := by ring
      _ ≤ ratio ^ 2 * (ν * (δ / 2)) := (div_le_iff₀ (mul_pos hν (half_pos hδ))).mp hsquare
      _ = _ := by ring
  rcases hu.annular_heat_charge_amplified_payment_or_lowInput_packets hν hmean hM
    (hr.trans ha) hat ht (R := 64) (ratio := ratio) (by norm_num) hratio (half_pos hδ) hlen hwidth
    0 D hD₀ v hhi hsol hv hcharge with hpay | ⟨Q, hQ, hpacket⟩
  · exact Or.inl (hp.trans hpay)
  · right
    let U := recurrentOwnershipInputs Q
    let d := (δ / 2) / 2 / (2 * (Real.sqrt (360 * 64) * Real.sqrt len))
    let frontier := (M * (d / (4 * Real.sqrt len))) / 2
    have hd : 0 < d := by dsimp only [d]; positivity
    have hfrontier : 0 < frontier := by dsimp only [frontier]; positivity
    obtain ⟨q, hq, hforce⟩ := hu.earlier_inputCluster_of_short_ownership_charge (C := 1)
      (hr.trans ha) hat ht hd zero_lt_one hM₀ hlen hwidth Q
      (by simpa only [Complex.ofReal_one, one_smul] using hpacket)
    have hforce' : M * (d / (4 * Real.sqrt len)) ≤ hu.ownershipInputClusterPower U q := by
      simpa only [div_one] using hforce
    have hpower : 2 * frontier ≤ hu.ownershipInputClusterPower U q := by
      dsimp only [frontier]
      linarith only [hforce']
    have hne {P : Finset OwnershipInputPacketIndex} (hP : frontier ≤ hu.ownershipInputClusterPower P q) : P.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hP
      exact hfrontier.not_ge hP
    have hU : U.Nonempty := hne (by linarith only [hpower, hfrontier])
    have hsupport (j : OwnershipInputPacketIndex) (hj : j ∈ U) :
        (ownershipInputPacketModes j ∩ annularCutoffModes (ratio * M)).Nonempty := by
      rcases Finset.mem_union.mp hj with hj | hj
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact (hQ i hi).1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact (hQ i hi).2
    have hband (k : WaveVector) (hk : k ∈ ownershipInputClusterModes U) : frequencyMagnitude k ≤ 4 * (ratio * M) := by
      obtain ⟨j, hj, hk'⟩ := Finset.mem_biUnion.mp hk
      exact ownershipInputPacket_frequency_le_of_cutoff_overlap (hsupport j hj) hk'
    obtain ⟨records, hcard, hrecords, hfind⟩ :=
      hu.exists_finite_input_cluster_crossing_registry (frontier := frontier) (hr.trans ha) ht U
    let events := floorTaylorQueueEvents U records a frontier (fun P => hu.ownershipInputClusterPower P a)
    have hevent (P : Finset OwnershipInputPacketIndex) (hPU : P ⊆ U)
        (hP : frontier ≤ hu.ownershipInputClusterPower P q) :
        ∃ time, (P, time) ∈ events ∧ time ∈ Ico a t ∧ frontier ≤ hu.ownershipInputClusterPower P time ∧
          (time = a ∨ (P, time) ∈ records) := by
      by_cases hstart : frontier ≤ hu.ownershipInputClusterPower P a
      · exact ⟨a, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨P,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hPU, hstart⟩, rfl⟩), ⟨le_rfl, hat⟩, hstart, Or.inl rfl⟩
      · obtain ⟨time, htime, hmem⟩ := hfind P hPU q ⟨hq.1, hq.2.le⟩ (lt_of_not_ge hstart) hP
        exact ⟨time, Finset.mem_union_left _ hmem, ⟨htime.1.le, htime.2.trans_lt hq.2⟩,
          (hrecords _ hmem).2.2.1.ge, Or.inr hmem⟩
    refine ⟨U, hU, hsupport, hband, records, hcard, hrecords, ?_⟩
    intro registeredEvents shells Dcut admitted
    have hadmitted : admitted ⊆ U := Finset.filter_subset _ _
    by_cases hA : frontier ≤ hu.ownershipInputClusterPower admitted q
    · obtain ⟨time, he, htime, hhit, _⟩ := hevent admitted hadmitted hA
      refine Or.inl ⟨(admitted, time), he, hne hA, Finset.Subset.rfl, htime, hhit, ?_, ?_⟩
      · intro active
        by_cases hcovered : admitted ⊆ floorTaylorQueueMarks active
        · exact Or.inl hcovered
        · obtain ⟨j, hjA, hj⟩ : ∃ j ∈ admitted, j ∉ floorTaylorQueueMarks active := by
            by_contra! h
            exact hcovered h
          refine Or.inr ⟨fun hactive => hj (Finset.mem_biUnion.mpr ⟨(admitted, time), hactive, hjA⟩), ?_⟩
          unfold floorTaylorQueueMarks
          rw [Finset.biUnion_insert]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun h => hj ?_⟩
          change j ∈ active.biUnion Prod.fst
          rw [h]
          exact Finset.mem_union_left _ hjA
      · intro γ width base allEvents active hallEvents hactive
        have hinsert : insert (admitted, time) active ⊆ allEvents := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hallEvents he
          · exact hactive hq'
        have hmarks : admitted ⊆ floorTaylorQueueMarks (insert (admitted, time) active) :=
          fun j hj => Finset.mem_biUnion.mpr ⟨(admitted, time), Finset.mem_insert_self _ _, hj⟩
        exact floorTaylorCanonicalHull_covers_selected_input_bands shells width base allEvents _ hinsert Dcut
          (fun h => (mem_annularCutoffModes.mp h).1 rfl) admitted hmarks
          (fun j hj => (Finset.mem_filter.mp hj).2)
    · let P := U \ admitted
      have hPU : P ⊆ U := Finset.sdiff_subset
      have hsum : hu.ownershipInputClusterPower P q + hu.ownershipInputClusterPower admitted q =
          hu.ownershipInputClusterPower U q := by
        unfold SolvesOn.ownershipInputClusterPower
        exact Finset.sum_sdiff hadmitted
      have hP : frontier ≤ hu.ownershipInputClusterPower P q := by linarith only [hpower, hsum, lt_of_not_ge hA]
      obtain ⟨time, _, htime, hhit, hwhere⟩ := hevent P hPU hP
      refine Or.inr ⟨P, hPU, hne hP, fun j hj => hsupport j (hPU hj), ?_, fun _ hj => (Finset.mem_sdiff.mp hj).2⟩
      rcases hwhere with rfl | hrec
      · exact Or.inl hhit
      · exact Or.inr ⟨time, ⟨(hrecords _ hrec).2.1.1, htime.2⟩, hrec⟩

/-- A contracted heat window carries the receiver charge on its physical interval. -/
def SolvesOn.HasFloorReceiverHeatPackets
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M η r t : ℝ) : Prop :=
    let δ := Real.sqrt M * η
    let a := ownershipHeatWindowStart ν 1 δ δ M r t
    let len := ownershipHeatWindowLength ν 1 δ δ
    let B := 2 * Real.sqrt len * Real.sqrt (360 * 64)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    r ≤ a ∧ a < t ∧ normalizedTime M t t - normalizedTime M t a ≤ len ∧
      (ν * (δ / 2) / Real.sqrt (360 * 64)) * M⁻¹ ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal ∧
      ∃ G : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure a t),
        ‖G‖ = B ∧ IntegrableOn (fun q => ⟪G q, F q⟫_ℂ) (Ioc a t) ∧
        δ ≤ ‖∫ q in Ioc a t, ⟪G q, F q⟫_ℂ‖ ∧
        ∃ Q : Finset OwnershipInteractionPacketIndex, δ ^ 2 / 2 ≤
          ∑ j ∈ Q, ‖∫ q in Ioc a t,
            ⟪((B : ℂ) • ownershipInteractionPacketAtom (r := a) (s := t) j) q, F q⟫_ℂ‖ ^ 2

set_option maxHeartbeats 750000 in
private theorem SolvesOn.floorReceiver_first_hit_heat_packets
    {T ν M η r t payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hM₁ : 1 ≤ M) (hη : 0 < η) (hr : 0 ≤ r) (hrt : r < t) (ht : t < T) (hpayment : 0 < payment) :
    let D := periodicFloorReceiverModes M
    let energy (q : ℝ) := ∑ k ∈ D, velocityModeEnergy (fun x => u (x, q)) k
    energy r ≤ (η / 2) ^ 2 → energy t = η ^ 2 → (∀ q ∈ Ico r t, energy q < η ^ 2) →
    let δ := Real.sqrt M * η
    let a := ownershipHeatWindowStart ν 1 δ δ M r t
    hu.HasFloorReceiverHeatPackets M η r t ∧
      (payment ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal ∨ hu.HasFloorReceiverInputRecord M η r t payment) := by
  intro D energy hreset hhit hfirst δ a
  let len := ownershipHeatWindowLength ν 1 δ δ
  let B := 2 * Real.sqrt len * Real.sqrt (360 * 64)
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hM := zero_lt_one.trans_le hM₁
  have hδ : 0 < δ := mul_pos (Real.sqrt_pos.mpr hM) hη
  have hδsq : δ ^ 2 = M * η ^ 2 := by dsimp only [δ]; rw [mul_pow, Real.sq_sqrt hM.le]
  obtain ⟨v, hsol, hprofile, hcap, hterm⟩ := hu.exists_annular_heat_terminal_test_of_first_band_hit
    hM hδ hr hrt ht D (by rw [hδsq, ← hhit]) (fun q hq => by
      rw [hδsq]
      exact mul_lt_mul_of_pos_left (hfirst q hq) hM)
  have hlo (k : WaveVector) (hk : k ∈ D) : 1 * M ≤ frequencyMagnitude k := by
    rw [one_mul]
    exact (Finset.mem_filter.mp hk).2.le
  have hhi (k : WaveVector) (hk : k ∈ D) : frequencyMagnitude k ≤ 64 * M :=
    (mem_annularCutoffModes.mp (Finset.mem_filter.mp hk).1).2
  have hD₀ : 0 ∉ D := fun h => (mem_annularCutoffModes.mp (Finset.mem_filter.mp h).1).1 rfl
  let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
  let power := ∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2
  have hroot : Real.sqrt (energy r) ≤ Real.sqrt (energy t) / 2 := by
    rw [hhit, Real.sqrt_sq hη.le, ← Real.sqrt_sq (half_pos hη).le]
    exact Real.sqrt_le_sqrt hreset
  have hexp : Real.exp (-(ν * (1 * M) ^ 2) * (t - r)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hν.le (sq_nonneg _)) (sub_nonneg.mpr hrt.le)))
  have hsmall : M ^ 2 * ‖periodicBandPairing D (fun k => heatFactor ν (t - r) k • v k) (c r)‖ ≤ δ / 2 := by
    calc
      _ ≤ M ^ 2 * (Real.exp (-(ν * (1 * M) ^ 2) * (t - r)) * Real.sqrt power * Real.sqrt (energy r)) :=
        mul_le_mul_of_nonneg_left (norm_periodicBandPairing_heat_le hν.le (sub_nonneg.mpr hrt.le)
          (by positivity) D hlo v (c r)) (sq_nonneg M)
      _ ≤ M ^ 2 * (1 * Real.sqrt power * (Real.sqrt (energy t) / 2)) := by gcongr
      _ = M ^ 2 * (Real.sqrt power * Real.sqrt (energy t)) / 2 := by ring
      _ ≤ δ / 2 := div_le_div_of_nonneg_right (hcap t ⟨hrt.le, le_rfl⟩) zero_le_two
  have hlen : 0 < len := ownershipHeatWindowLength_pos hν zero_lt_one
  have hB : 0 < B := by dsimp only [B]; positivity
  have hcal : B * Real.sqrt ν / Real.sqrt ν = B := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hν).ne'
  have hcharge : B * (δ / 2) / (Real.sqrt len * Real.sqrt (360 * 64)) = δ := by
    dsimp only [B]
    field_simp
  obtain ⟨ha, hat, hwidth⟩ := ownershipHeatWindowStart_bounds (A := δ) (M := δ) hν zero_lt_one hM hrt
  have hphys := hu.annular_heat_window_convection_charge hν zero_lt_one hM hr hrt ht hδ hδ D v
    hlo hcap hsmall hterm
  have hpay := hu.root_payment_of_annular_heat_window_convection_charge hν hmean hM (hr.trans ha) hat.le ht
    (show (0 : ℝ) < 64 by norm_num) zero_lt_one 0 D hD₀ v hhi hsol hprofile hphys
  have hpackets := hu.annular_heat_window_reset_or_charged_bundle (ρ := 1) (A := δ) (M := δ)
    (R := 64) (B := 1) (C := B * Real.sqrt ν) hν hmean zero_lt_one hM hr hrt ht hδ hδ
    (by norm_num) zero_lt_one (by positivity) D v hlo hhi hsol hprofile hcap hterm
  refine ⟨?_, hu.floorReceiver_heat_payment_or_input_record hν hmean hM₁ hη hr hrt ht hpayment v hsol
    (by simpa only [one_pow] using hprofile) hphys⟩
  refine ⟨ha, hat, hwidth, by simpa only [one_pow, mul_one] using hpay, ?_⟩
  rcases hpackets with hbad | hpackets
  · exact (not_lt_of_ge hsmall hbad).elim
  · change ∃ G : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure a t),
      ‖G‖ = B * Real.sqrt ν / Real.sqrt ν ∧ IntegrableOn (fun q => ⟪G q, F q⟫_ℂ) (Ioc a t) ∧
      (B * Real.sqrt ν / Real.sqrt ν) * (δ / 2) / (Real.sqrt len * Real.sqrt (360 * 64 * (1 : ℝ) ^ 2)) ≤
        ‖∫ q in Ioc a t, ⟪G q, F q⟫_ℂ‖ ∧
      ∃ Q : Finset OwnershipInteractionPacketIndex,
        ((B * Real.sqrt ν / Real.sqrt ν) * (δ / 2) / (Real.sqrt len * Real.sqrt (360 * 64 * (1 : ℝ) ^ 2))) ^ 2 / 2 ≤
          ∑ j ∈ Q, ‖∫ q in Ioc a t,
            ⟪((↑(B * Real.sqrt ν / Real.sqrt ν) : ℂ) • ownershipInteractionPacketAtom (r := a) (s := t) j) q, F q⟫_ℂ‖ ^ 2 at hpackets
    simpa only [hcal, one_pow, mul_one, hcharge] using hpackets

set_option maxHeartbeats 1400000 in
/-- The first physical receiver hit is shared by all masks and signed cells
    with this floor. Every two-low test meets its budget through that hit. -/
theorem SolvesOn.exists_floorReceiver_heat_before_excess_work
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) :
    ∃ C > (0 : ℝ), ∀ {r s M η τ payment : ℝ},
      0 ≤ r → r ≤ s → s < T → 1 ≤ M → 0 < η → 0 < payment →
      periodicFloorReceiverEnergy M u r ≤ (η / 2) ^ 2 →
      C * (M ^ 3 * Real.sqrt M) * η * (dissipationMeasure T ν 0 u (Ioc r s)).toReal ≤ ν * τ →
      let bounded (stop : ℝ) := ∀ {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
        (test : PeriodicRetainedTransitionTest K N E L),
        (∀ k ∈ K, M ≤ periodicDyadicScale k) → ∀ q ∈ Icc r stop, |test.floorLowLowWork hu M r q| ≤ τ
      bounded s ∨ ∃ t ∈ Ioo r s, periodicFloorReceiverEnergy M u t = η ^ 2 ∧
        (∀ v ∈ Ico r t, periodicFloorReceiverEnergy M u v < η ^ 2) ∧ bounded t ∧
        let δ := Real.sqrt M * η
        let a := ownershipHeatWindowStart ν 1 δ δ M r t
        hu.HasFloorReceiverHeatPackets M η r t ∧
          (payment ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal ∨ hu.HasFloorReceiverInputRecord M η r t payment) := by
  obtain ⟨C, hC, hwork⟩ := hu.exists_floorLowLowWork_dissipation_bound hν
  refine ⟨C, hC, ?_⟩
  intro r s M η τ payment hr hrs hs hM hη hpayment hreset hbudget bounded
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  have hbounded {stop : ℝ} (hstop : stop ≤ s)
      (hcap : ∀ v ∈ Icc r stop, periodicFloorReceiverEnergy M u v ≤ η ^ 2) : bounded stop := by
    intro K N E L test hKM q hq
    have htestCap (v : ℝ) (hv : v ∈ Icc r q) : test.floorReceiverEnergy M u v ≤ η ^ 2 :=
      (test.floorReceiverEnergy_le_physical u v).trans (hcap v ⟨hv.1, hv.2.trans hq.2⟩)
    have hdiss : (μ (Ioc r q)).toReal ≤ (μ (Ioc r s)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Ioc_subset_Ioc_right (hq.2.trans hstop)))
    apply le_of_mul_le_mul_left _ hν
    exact ((hwork test hM hKM ∅ ∅ hr hq.1 ((hq.2.trans hstop).trans_lt hs) hη htestCap).2.trans
      (mul_le_mul_of_nonneg_left hdiss (by positivity))).trans hbudget
  by_cases hcap : ∀ v ∈ Icc r s, periodicFloorReceiverEnergy M u v ≤ η ^ 2
  · exact Or.inl (hbounded le_rfl hcap)
  · push Not at hcap
    obtain ⟨v, hv, hlarge⟩ := hcap
    have hreset' : periodicFloorReceiverEnergy M u r < η ^ 2 :=
      hreset.trans_lt (pow_lt_pow_left₀ (half_lt_self hη) (half_pos hη).le (by norm_num))
    obtain ⟨t, ht, hhit, hfirst⟩ := exists_first_crossing hv.1
      (hu.continuousOn_periodicFloorReceiverEnergy hr (hv.2.trans_lt hs) M) hreset' hlarge.le
    have htv : t < v := lt_of_le_of_ne ht.2 (fun he => hlarge.ne' (he ▸ hhit))
    have hts := htv.trans_le hv.2
    have hcap' (a : ℝ) (ha : a ∈ Icc r t) : periodicFloorReceiverEnergy M u a ≤ η ^ 2 := by
      rcases lt_or_eq_of_le ha.2 with ha' | rfl
      · exact (hfirst a ⟨ha.1, ha'⟩).le
      · exact hhit.le
    exact Or.inr ⟨t, ⟨ht.1, hts⟩, hhit, hfirst, hbounded hts.le hcap',
      hu.floorReceiver_first_hit_heat_packets hν hmean hM hη hr ht.1 (hts.trans hs) hpayment hreset hhit hfirst⟩

set_option maxHeartbeats 1300000 in
/-- At the fixed amplitude `M⁻⁶`, the compact regular prefix is quiet for
    every sufficiently high receiver annulus. Any first heat window on
    the block starts strictly after the prescribed ledger time. -/
theorem SolvesOn.exists_floorReceiver_cap_or_late_heat
    {T ν r b payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : 0 ≤ r) (hrb : r ≤ b) (hb : b < T) (hpayment : 0 < payment) :
    ∃ Q > (0 : ℝ), ∀ {M s : ℝ}, 1 ≤ M → Q ≤ M ^ 2 → s < T →
      let η := (M ^ 6)⁻¹
      let energy := periodicFloorReceiverEnergy M u
      (∀ v ∈ Icc r s, energy v ≤ η ^ 2) ∨
        ∃ t ∈ Ioo b s, energy t = η ^ 2 ∧ (∀ v ∈ Ico r t, energy v < η ^ 2) ∧
          let δ := Real.sqrt M * η
          let a := ownershipHeatWindowStart ν 1 δ δ M r t
          b < a ∧ hu.HasFloorReceiverHeatPackets M η r t ∧
            (payment ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal ∨ hu.HasFloorReceiverInputRecord M η r t payment) := by
  let mid := (b + T) / 2
  have hbmid : b < mid := by dsimp only [mid]; linarith only [hb]
  have hmidT : mid < T := by dsimp only [mid]; linarith only [hb]
  obtain ⟨U, hU, htail⟩ := hu.exists_high_bandEnergy_decay_on_prefix hmidT 6
  let len := ownershipHeatWindowLength ν 1 1 1
  let Q := max 1 (max (4 * U) (len / (mid - b) + 1))
  refine ⟨Q, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro M s hM hQ hs η energy
  have hM₀ := zero_lt_one.trans_le hM
  have hη : 0 < η := inv_pos.mpr (pow_pos hM₀ _)
  have hU' : U ≤ M ^ 2 / 4 := by
    have h := (le_max_left (4 * U) (len / (mid - b) + 1)).trans ((le_max_right 1 _).trans hQ)
    linarith only [h]
  have hprefix (v : ℝ) (hv : v ∈ Icc r mid) : energy v ≤ (η / 2) ^ 2 := by
    have hmoment : M ^ 14 * energy v ≤ U :=
      htail v ⟨hr.trans hv.1, hv.2⟩ hM₀ (periodicFloorReceiverModes M) (fun k hk => (Finset.mem_filter.mp hk).2.le)
    apply le_of_mul_le_mul_left _ (pow_pos hM₀ 14)
    rw [show M ^ 14 * (η / 2) ^ 2 = M ^ 2 / 4 by dsimp only [η]; field_simp [hM₀.ne']; ring]
    exact hmoment.trans hU'
  by_cases hcap : ∀ v ∈ Icc r s, energy v ≤ η ^ 2
  · exact Or.inl hcap
  · push Not at hcap
    obtain ⟨v, hv, hexcess⟩ := hcap
    have hreset := hprefix r ⟨le_rfl, hrb.trans hbmid.le⟩
    have hhalf : (η / 2) ^ 2 < η ^ 2 := pow_lt_pow_left₀ (half_lt_self hη) (half_pos hη).le (by norm_num)
    obtain ⟨t, ht, hhit, hfirst⟩ := exists_first_crossing hv.1
      (hu.continuousOn_periodicFloorReceiverEnergy hr (hv.2.trans_lt hs) M) (hreset.trans_lt hhalf) hexcess.le
    have htv : t < v := lt_of_le_of_ne ht.2 (fun he => hexcess.ne' (he ▸ hhit))
    have hts := htv.trans_le hv.2
    have hlate : mid < t := lt_of_not_ge fun htm => ((hprefix t ⟨ht.1.le, htm⟩).trans_lt hhalf).ne hhit
    let δ := Real.sqrt M * η
    have hδ : 0 < δ := mul_pos (Real.sqrt_pos.mpr hM₀) hη
    have hlen : ownershipHeatWindowLength ν 1 δ δ = len := by
      dsimp only [ownershipHeatWindowLength, len]
      rw [mul_div_assoc, div_self hδ.ne', mul_one, div_one]
    have hwindow : len / M ^ 2 < mid - b := by
      apply (div_lt_iff₀ (pow_pos hM₀ 2)).mpr
      rw [mul_comm (mid - b)]
      apply (div_lt_iff₀ (sub_pos.mpr hbmid)).mp
      have h := (le_max_right (4 * U) (len / (mid - b) + 1)).trans ((le_max_right 1 _).trans hQ)
      linarith only [h]
    have hfresh : b < ownershipHeatWindowStart ν 1 δ δ M r t := by
      unfold ownershipHeatWindowStart
      rw [hlen]
      exact (show b < t - len / M ^ 2 by linarith only [hwindow, hlate]).trans_le (le_max_right _ _)
    exact Or.inr ⟨t, ⟨hbmid.trans hlate, hts⟩, hhit, hfirst, hfresh,
      hu.floorReceiver_first_hit_heat_packets hν hmean hM hη hr ht.1 (hts.trans hs) hpayment hreset hhit hfirst⟩

/-- If the receiver annulus stays within the cap, the marked work, the
    four recombined input cuts, and the remaining receiver work are small
    at root scale. A first hit gives a heat payment or a finite input record. -/
theorem SolvesOn.eventually_floorReceiver_first_crossing_or_small
    {T ν r B charge detector testConstant aboveTestConstant payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r)
    {root finish : ℕ → ℝ} {seed : ℕ → Finset WaveVector}
    (hroot : Tendsto root atTop atTop) (hfinish : ∀ n, finish n < T)
    (exits : ∀ n, RecurrentBlockBandExit hu r (finish n) (root n) B
      (root n ^ (5 / 9 : ℝ) / 4) charge detector testConstant aboveTestConstant (seed n))
    {b : ℝ} (hrb : r ≤ b) (hb : b < T) {ε : ℝ} (hε : 0 < ε) (hpayment : 0 < payment) :
    ∀ᶠ n in atTop, let e := exits n
      let M := max 0 (root n ^ (5 / 9 : ℝ) / 4)
      let η := (M ^ 6)⁻¹
      let D := periodicFloorReceiverModes M
      let energy (t : ℝ) := ∑ k ∈ D, velocityModeEnergy (fun x => u (x, t)) k
      (∀ {a q : ℝ}, r ≤ a → a ≤ q → q ≤ e.time →
        root n * |e.transition.floorLowLowBandMarkedWork hu M e.chartRegistry.packets
          (floorTaylorQueueMarks e.taylorActive) a q| ≤ ε ∧
        root n * |e.transition.floorLowLowWork hu M a q| ≤ ε ∧
        (∀ (auxiliary : PeriodicFramePhase → ℝ) (hb' : Measurable auxiliary) (hb₁' : ∀ z, |auxiliary z| ≤ 1),
          root n * |e.transition.floorPatchedNearReceiverWork u M auxiliary hb' hb₁' a q| ≤ ε) ∧
        (∀ {K' : Finset ℤ}, e.shells ⊆ K' →
          ∀ (auxiliary : PeriodicFramePhase → ℝ) (hb' : Measurable auxiliary) (hb₁' : ∀ z, |auxiliary z| ≤ 1),
            (∀ k ∉ K', ∀ z : PacketTorus × WaveVector, auxiliary (k, z) = 0) →
            (root n * |e.transition.floorPatchedOldReceiverWork u M none auxiliary hb' hb₁' a q -
              e.transition.floorPatchedLowInputReceiverWork u M auxiliary hb' hb₁' a q| ≤ ε) ∧
            ((∀ k x n, auxiliary (k, (x, -n)) = auxiliary (k, (x, n))) →
              root n * e.transition.sumAbsFloorPatchedInputWork u M auxiliary hb' hb₁' a q ≤ ε))) ∨
      ∃ t ∈ Ioo b e.time, energy t = η ^ 2 ∧ (∀ v ∈ Ico r t, energy v < η ^ 2) ∧
        b < ownershipHeatWindowStart ν 1 (Real.sqrt M * η) (Real.sqrt M * η) M r t ∧
        hu.HasFloorReceiverHeatPackets M η r t ∧
        (payment ≤ (dissipationMeasure T ν 0 u
          (Ioc (ownershipHeatWindowStart ν 1 (Real.sqrt M * η) (Real.sqrt M * η) M r t) t)).toReal ∨
          hu.HasFloorReceiverInputRecord M η r t payment) := by
  obtain ⟨C, hC, hwork⟩ := hu.exists_floorLowLowWork_dissipation_bound hν
  obtain ⟨Q, _, hcapOrLate⟩ := hu.exists_floorReceiver_cap_or_late_heat hν hmean hr hrb hb hpayment
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  let budget := (μ (Ioo r T)).toReal
  let coefficient := 16 * C * budget
  let receiverCoefficient := (1843200 * cellEnergy 0 u₀) * (T - r) * 16
  have hlim : Tendsto (fun n => coefficient * root n ^ (-(1 / 9 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp hroot).const_mul coefficient
  have hlimReceiver : Tendsto (fun n => receiverCoefficient * root n ^ (-(1 / 9 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp hroot).const_mul receiverCoefficient
  have hsmall := (tendsto_order.mp hlim).2 _ (mul_pos hν hε)
  have hsmallReceiver := (tendsto_order.mp hlimReceiver).2 _ hε
  filter_upwards [tendsto_atTop.mp hroot (max 16 (16 * Q)), hsmall, hsmallReceiver] with n hn hsmalln hsmallReceiverN
  intro e M η D energy
  have hroot₀ : 0 < root n := zero_lt_one.trans_le e.scale_ge_one
  have hM : 1 ≤ M := one_le_recurrent_floor_of_scale_ge16 ((le_max_left _ _).trans hn)
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hη : 0 < η := inv_pos.mpr (pow_pos hM₀ _)
  have heT := e.time_mem.2.trans (hfinish n)
  have hcut : Real.sqrt (root n) / 4 ≤ M :=
    (div_le_div_of_nonneg_right (sqrt_le_recurrent_floor_power e.scale_ge_one) (by norm_num)).trans (le_max_right _ _)
  have hsquare := pow_le_pow_left₀ (by positivity) hcut 2
  rw [div_pow, Real.sq_sqrt hroot₀.le] at hsquare
  have hlargeScale : 16 * Q ≤ root n := (le_max_right _ _).trans hn
  have hQ : Q ≤ M ^ 2 := by
    linarith only [hlargeScale, hsquare]
  rcases hcapOrLate hM hQ heT with hcap | hlate
  · left
    intro a q ha haq hqe
    have henergy (t : ℝ) (ht : t ∈ Icc a q) : e.transition.floorReceiverEnergy M u t ≤ η ^ 2 := by
      exact (e.transition.floorReceiverEnergy_le_physical u t).trans (hcap t ⟨ha.trans ht.1, ht.2.trans hqe⟩)
    have hKM (k : ℤ) (hk : k ∈ e.shells) : M ≤ periodicDyadicScale k :=
      max_le (periodicDyadicScale_pos k).le ((e.shell_range k).mp hk).2.1
    have hqT := hqe.trans_lt heT
    have hbound := hwork e.transition hM hKM e.chartRegistry.packets (floorTaylorQueueMarks e.taylorActive)
      (hr.trans ha) haq hqT hη henergy
    have hpay : (μ (Ioc a q)).toReal ≤ budget :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans_lt hqT⟩))
    have hsqrt : Real.sqrt M ≤ M := (Real.sqrt_le_left hM₀.le).mpr
      (by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hM hM₀.le)
    have hnormalize (work : ℝ)
        (hwork : ν * |work| ≤ C * (M ^ 3 * Real.sqrt M) * η * (μ (Ioc a q)).toReal) : root n * |work| ≤ ε := by
      apply le_of_mul_le_mul_left _ hν
      calc
        _ = root n * (ν * |work|) := by ring
        _ ≤ root n * (C * (M ^ 3 * Real.sqrt M) * η * (μ (Ioc a q)).toReal) :=
          mul_le_mul_of_nonneg_left hwork hroot₀.le
        _ ≤ root n * (C * (M ^ 3 * M) * η * budget) := by gcongr
        _ = C * budget * (root n / M ^ 2) := by dsimp only [η]; field_simp [hM₀.ne']
        _ = coefficient * root n ^ (-(1 / 9 : ℝ)) := by
          rw [show root n / M ^ 2 = _ from recurrent_scale_div_floor_sq hroot₀]
          dsimp only [coefficient]
          ring
        _ ≤ _ := hsmalln.le
    refine ⟨hnormalize _ hbound.1, hnormalize _ hbound.2, ?_⟩
    · have hE₀ := cellEnergy_nonneg 0 u₀
      have hlength : q - a ≤ T - r := by linarith only [ha, hqT.le]
      have htotal : 0 ≤ T - r := (sub_nonneg.mpr haq).trans hlength
      have hpow : M ^ 2 ≤ M ^ 3 := by
        rw [pow_succ M 2]
        exact le_mul_of_one_le_right (sq_nonneg _) hM
      have hscaled (J A : ℝ) (hA₀ : 0 ≤ A) (hA : A ≤ 1843200 * cellEnergy 0 u₀)
          (hJ : |J| ≤ A * (q - a) * (M ^ 3 * η)) : root n * |J| ≤ ε := by
        calc
          _ ≤ root n * (A * (q - a) * (M ^ 3 * η)) := mul_le_mul_of_nonneg_left hJ hroot₀.le
          _ ≤ root n * (A * (T - r) * (M ^ 3 * η)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlength hA₀)
              (mul_nonneg (pow_nonneg hM₀.le _) hη.le)) hroot₀.le
          _ = A * (T - r) * (root n / M ^ 3) := by dsimp only [η]; field_simp [hM₀.ne']
          _ ≤ A * (T - r) * (root n / M ^ 2) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hroot₀.le (sq_pos_of_pos hM₀) hpow) (mul_nonneg hA₀ htotal)
          _ ≤ (1843200 * cellEnergy 0 u₀) * (T - r) * (root n / M ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA htotal) (by positivity)
          _ = receiverCoefficient * root n ^ (-(1 / 9 : ℝ)) := by
            rw [show root n / M ^ 2 = _ from recurrent_scale_div_floor_sq hroot₀]
            dsimp only [receiverCoefficient]
            ring
          _ ≤ _ := hsmallReceiverN.le
      constructor
      · intro auxiliary hb' hb₁'
        exact hscaled _ _ (mul_nonneg (by norm_num) hE₀) le_rfl
          (e.transition.abs_floorPatchedNearReceiverWork_le_of_energy_cap hu hν.le
            (hr.trans ha) haq hqT hKM hM hη.le auxiliary hb' hb₁' henergy)
      · intro K' hK' auxiliary hb' hb₁' haux
        constructor
        · exact hscaled _ _ (mul_nonneg (by norm_num) hE₀)
            (mul_le_mul_of_nonneg_right (by norm_num) hE₀)
            (e.transition.abs_floorPatchedOldReceiverWork_sub_lowInput_le_of_energy_cap hu hν.le
              (hr.trans ha) haq hqT hK' hKM hM hη.le auxiliary hb' hb₁' haux henergy)
        · intro hreflect
          let work := e.transition.sumAbsFloorPatchedInputWork u M auxiliary hb' hb₁' a q
          have hnonneg : 0 ≤ work := by dsimp only [work, PeriodicRetainedTransitionTest.sumAbsFloorPatchedInputWork]; positivity
          have hbound := e.transition.sum_abs_floorPatchedInputWork_le_of_energy_cap hu hν.le
            (hr.trans ha) haq hqT hK' hKM hM hη.le e.section_reflect e.mask_reflect auxiliary hb' hb₁' haux hreflect henergy
          have hnormal := hscaled work (921600 * cellEnergy 0 u₀) (mul_nonneg (by norm_num) hE₀)
            (mul_le_mul_of_nonneg_right (by norm_num) hE₀) (by rwa [abs_of_nonneg hnonneg])
          simpa only [abs_of_nonneg hnonneg] using hnormal
  · exact Or.inr hlate

/-- An outside-shell detector and the earlier parent recorded by its
    preassigned spatial registry. -/
def RecurrentBlockBandExit.HasStagedBandParent
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (labels : Finset OwnershipInputPacketIndex) (frontier b payment q : ℝ)
    (stages : ∀ R ∈ e.transportRadii, TransportHeatInputRegistry hu (max b r) s R
      (Real.sqrt (frontier / 2) / R) payment) : Prop :=
  let reset := max b r
  let M := max 0 floor
  ∃ P ⊆ labels, P.Nonempty ∧
    ∃ t ∈ Ioo reset q, ∃ R > (0 : ℝ), ∃ hRmem : R ∈ e.transportRadii,
    let D := ownershipInputClusterModes P
    let stage := stages R hRmem
    let A := Real.sqrt (frontier / 2) / R
    let α := (1 / 16 : ℝ) * Real.sqrt scale
    let cutoff := transportHeatInputCutoff ν R A payment
    let level := transportHeatInputLevel ν (T - reset) R A payment
    ((R = 8 * floor ∧ ∀ i ∈ D, frequencyMagnitude i < R) ∨
      (R = 4 * (4 * periodicDyadicScale ((e.cutoff + 3 : ℕ) : ℤ)) ∧
        ∀ i ∈ D, B * scale < 8 * frequencyMagnitude i ∧ frequencyMagnitude i ≤ R)) ∧
    (∀ i ∈ D, M / 4 ≤ frequencyMagnitude i) ∧
    frontier / 2 ≤ ∑ i ∈ D, frequencyMagnitude i ^ 2 * velocityModeEnergy (fun x => u (x, t)) i ∧
    ∃ v : WaveVector → ComplexVelocity, (∀ i ∉ D, v i = 0) ∧
      (∀ i, waveDot i (v i) = 0) ∧ (∑ i ∈ D, ∑ j : Fin 3, ‖v i j‖ ^ 2) = 1 ∧
      A ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))).re ∧
      (∀ a ∈ Ico r t, ‖periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, a)))‖ <
        (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))).re) ∧
      hu.HasTransportHeatPackets D v α R A reset t ∧
      hu.HasTransportHighInputRecord D α R A reset t payment (stage.packets : Set OwnershipSpatialSourceIndex) ∧
      ∃ S : Finset OwnershipInputPacketIndex, S.Nonempty ∧ ∃ z ∈ Ioo reset t,
        (S, z) ∈ stage.records ∧
        (∀ k ∈ ownershipInputClusterModes S, α / 16 ≤ frequencyMagnitude k) ∧
        HeatInputVelocityParent u reset z cutoff level S

abbrev RecurrentBlockBandExit.HasStagedTransportParent
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (b payment q : ℝ)
    (stages : ∀ R ∈ e.transportRadii, TransportHeatInputRegistry hu (max b r) s R
      (Real.sqrt (e.transportRegistry.frontier / 2) / R) payment) : Prop :=
  e.HasStagedBandParent (ownershipRegistryInputLabels e.transportRegistry.packets)
    e.transportRegistry.frontier b payment (q - e.transportRegistry.gap / 2) stages

/-- A saturated above-floor test stays within tolerance or regenerates
    an earlier input in one of the two preassigned shell registries. -/
def RecurrentBlockBandExit.HasStagedAboveFloorRoute
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (b payment : ℝ) : Prop :=
  let work (t : ℝ) := e.transition.highInputWork hu (max 0 floor) r t
  let tol := charge / 16 / scale
  let registry := e.aboveFloorRegistry
  ∃ stages : ∀ R ∈ e.transportRadii, TransportHeatInputRegistry hu (max b r) s R
      (Real.sqrt (registry.frontier / 2) / R) payment,
    (∀ t ∈ Icc r e.time, |work t| ≤ tol) ∨
      ∃ q ∈ Ioo b e.time, |work q| = tol ∧ (∀ v ∈ Ico r q, |work v| < tol) ∧
        e.HasStagedBandParent (ownershipRegistryInputLabels registry.packets) registry.frontier b payment q stages

/-- The raw and unmarked transport tests share the block's preassigned
    registries for their outside-shell detectors. -/
def RecurrentBlockBandExit.HasStagedTransportRoute
    {T ν r s scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds)
    (b payment : ℝ) : Prop :=
  let reset := max b r
  let M := max 0 floor
  let tol := charge / 16 / scale
  let registry := e.transportRegistry
  let markedHigh := registry.markedHighInputs e.shells e.sectionModes M e.taylorActive
  let unmarked (t : ℝ) := e.transition.floorTransportUnmarkedWork hu M r t registry.packets markedHigh
  ∃ stages : ∀ R ∈ e.transportRadii, TransportHeatInputRegistry hu reset s R
      (Real.sqrt (registry.frontier / 2) / R) payment,
    (∀ x ∈ registry.admittedEvents e.shells e.sectionModes M, reset < x.2) ∧
    ((∀ t ∈ Icc r e.time, |e.transition.floorTransportResidualWork M u r t| ≤ tol) ∨
      ∃ q ∈ Ioo b e.time, |e.transition.floorTransportResidualWork M u r q| = tol ∧
        (∀ v ∈ Ico r q, |e.transition.floorTransportResidualWork M u r v| < tol) ∧
        ((∃ x ∈ registry.admittedEvents e.shells e.sectionModes M,
            x.1.Nonempty ∧ x.1 ⊆ floorTaylorQueueMarks e.taylorActive ∧ x.2 ∈ Ioc reset (q - registry.gap)) ∨
          e.HasStagedTransportParent b payment q stages)) ∧
    ((∀ t ∈ Icc r e.time, |unmarked t| ≤ tol) ∨
      ∃ q ∈ Ioo b e.time, |unmarked q| = tol ∧ (∀ v ∈ Ico r q, |unmarked v| < tol) ∧
        e.HasStagedTransportParent b payment q stages)

/-- Chronological recurrent exits at one reset beyond the frozen ledger,
    with the initial seed choice specified for each selected shell. -/
abbrev SolvesOn.DiagonalRecurrentBandExitsAfter
    {T ν R ledgerEnd : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} {basePoint : Space}
    (hu : SolvesOn (before T) ν u₀ u p)
    (w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u basePoint)
    (roots shell : ℕ → ℕ) (seedSet : ℝ → Finset WaveVector → Finset WaveVector) : Prop :=
    let scale (n : ℕ) := (w n).paid.scale
    let lower (k : ℕ) := R ^ shell k * scale (roots k)
    let floor (k : ℕ) := lower k ^ (5 / 9 : ℝ) / 4
    let detector := fourierFrontierEnergy ν / R / 4
    let B := 3072 * R
    let charge := detector / 8
    ∃ testConstant > (0 : ℝ), ∃ aboveTestConstant > (0 : ℝ), ∃ r ∈ Ico 0 T, ledgerEnd < r ∧
    ∃ pick : ℕ → ℕ, StrictMono pick ∧ Tendsto (lower ∘ pick) atTop atTop ∧
    ∃ visits : ℕ → Finset ℕ, ∃ terminal : ℕ → ℕ, StrictMono terminal ∧
      Tendsto (fun n => (w (terminal n)).paid.right) atTop (𝓝 T) ∧
      (∀ n, n + 1 ≤ (visits n).card ∧ terminal n ∈ visits n ∧
        (∀ j ∈ visits n, j ∈ RelativeShell scale R (roots (pick n)) (shell (pick n)) ∧
          r < (w j).paid.left ∧ (w j).paid.right ≤ (w (terminal n)).paid.right) ∧
        lower (pick n) * highVelocityEnergy (fun x => u (x, r)) (floor (pick n)) < ((2 : ℝ)⁻¹) ^ n) ∧
     ∃ exits : ∀ n, RecurrentBlockBandExit hu r (w (terminal n)).paid.right
       (lower (pick n)) B (floor (pick n)) charge detector testConstant aboveTestConstant
       (seedSet (lower (pick n)) ((visits n).biUnion fun j => (w j).output)),
      (∀ n, lower (pick n) * (2 * (exits n).taylorTolerance) = (charge / 16) * ((2 : ℝ)⁻¹) ^ n) ∧
      (∀ᶠ n in atTop, (exits n).ShortTaylorPartition 2 1) ∧
      (∀ n, let e := exits n
        let M := max 0 (floor (pick n))
        let marks := floorTaylorQueueMarks e.taylorActive
        let transportMarks := e.transportRegistry.markedHighInputs e.shells e.sectionModes M e.taylorActive
        let packets := e.transportRegistry.packets
        ∀ {a b : ℝ}, r ≤ a → a ≤ b → b ≤ e.time →
          lower (pick n) *
            |e.transition.floorTransportResidualWork M u a b -
              e.transition.floorTransportUnmarkedWork hu M a b packets transportMarks -
              e.transition.floorTransportLocalizedMarkedWork hu M a b packets transportMarks| ≤
              (charge / 16) * ((2 : ℝ)⁻¹) ^ n ∧
          ((∀ t ∈ Icc r e.time,
            |e.transition.floorTransportUnmarkedWork hu M r t packets transportMarks| ≤ charge / 16 / lower (pick n)) →
            lower (pick n) * |e.transition.floorTransportResidualWork M u a b -
              e.transition.floorTransportLocalizedMarkedWork hu M a b packets transportMarks| ≤
              charge / 8 + (charge / 16) * ((2 : ℝ)⁻¹) ^ n) ∧
          (e.transition.second = false →
            let chartWork (part : FloorChartContribution) := e.transition.floorChartUnmarkedWork hu part M
              e.taylorChart.center e.taylorChart.cutoff e.chartRegistry.packets marks a b
            lower (pick n) *
              (|e.transition.floorTaylorUnmarkedIntervalWork (M := M) hu e.taylorChart e.taylorRegistry.packets marks a b| +
                |chartWork .affine| + |chartWork .exterior|) ≤ 3 * ((charge / 16) * ((2 : ℝ)⁻¹) ^ n) ∧
            lower (pick n) * |e.transition.floorTransportMarkedWorkInPlacement hu M a b packets transportMarks true| ≤
              (charge / 32) * ((2 : ℝ)⁻¹) ^ n)) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
        let e := exits n
        let root := lower (pick n)
        let M := max 0 (floor (pick n))
        ∀ {a b : ℝ}, r ≤ a → a ≤ b → b ≤ e.time →
          let marks := floorTaylorQueueMarks e.taylorActive
          let chartMarked (part : FloorChartContribution) := e.transition.floorChartMarkedWork hu part M
            e.taylorChart.center e.taylorChart.cutoff e.chartRegistry.packets marks a b
          let lowMarked := e.transition.floorLowLowBandMarkedWork hu M e.chartRegistry.packets marks a b
          root * |e.transition.floorTaylorMarkedWork hu M e.taylorChart.center e.taylorChart.cutoff
            e.taylorRegistry.packets marks a b| ≤ ε ∧
          root * |chartMarked .affine| ≤ ε ∧
          root * |lowMarked - chartMarked .exterior| ≤ ε ∧
          (e.transition.second = false →
            root * |e.floorTaylorWork a b| ≤ ε ∧
            root * |e.transition.floorChartWork .affine M u e.taylorChart.center e.taylorChart.cutoff a b| ≤ ε ∧
            root * |e.transition.floorLowLowWork hu M a b - chartMarked .exterior| ≤ ε ∧
            root * |e.transition.floorLowLowWork hu M a b - lowMarked| ≤ ε)) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
        let e := exits n
        let root := lower (pick n)
        let M := max 0 (floor (pick n))
        ∃ R₀ ≥ 8 * M, ∃ K : Finset ℤ, e.shells ⊆ K ∧ ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀,
          let auxiliary := e.floorInputHullMask basePoint K A
          ∃ hb : Measurable auxiliary, ∃ hb₁ : ∀ z, |auxiliary z| ≤ 1,
            e.transition.FloorLowLowPatchedBalance hu M auxiliary hb hb₁ e.chartRegistry.packets
              (floorTaylorQueueMarks e.taylorActive) ∧
            (∀ R ≥ R₀, ∀ {a q : ℝ}, r ≤ a → a ≤ q → q ≤ e.time →
              root * |e.transition.floorPatchedOldReceiverWork u M none auxiliary hb hb₁ a q -
                e.transition.floorPatchedOldReceiverWork u M (some R) auxiliary hb hb₁ a q| ≤ ε) ∧
            ∀ {a q : ℝ}, r ≤ a → a ≤ q → q ≤ e.time → e.transition.second = false →
              root * |e.transition.floorLowLowWork hu M a q -
                e.transition.floorLowLowLocalizedMarkedWork hu M e.chartRegistry.packets
                  (floorTaylorQueueMarks e.taylorActive) (periodicFloorPatchedMask M e.transition.mask auxiliary)
                  (periodicFloorPatchedMask_measurable M e.transition.maskMeasurable hb)
                  (periodicFloorPatchedMask_abs_le_one M e.transition.maskBound hb₁) a q| ≤ ε ∧
              root * |e.transition.floorLowLowLocalizedWork hu M auxiliary hb hb₁ a q -
                e.transition.floorLowLowLocalizedMarkedWork hu M e.chartRegistry.packets
                  (floorTaylorQueueMarks e.taylorActive) auxiliary hb hb₁ a q| ≤ ε) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
        let e := exits n
        let root := lower (pick n)
        let M := max 0 (floor (pick n))
        ∀ t ∈ Icc r e.time,
          let U := periodicLowFrequencyVelocity M (fun y => u (y, t))
          let center := e.taylorChart.center t
          spatialDivergence U center = 0 ∧ ‖fderiv ℝ U center‖ ≤ ε * root ^ 2 ∧
          ∀ x ∈ periodicCell 0, e.taylorChart.cutoff (t, x) ≠ 0 →
            ‖spatialAffineRemainder U center (x - center)‖ ≤ ε * root) ∧
      (∀ c₀ > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀, ∀ᶠ n in atTop,
        let e := exits n
        let root := lower (pick n)
        let M := max 0 (floor (pick n))
        ∀ t ∈ Ioc r e.time, ∀ x : Space,
          c₀ * root ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity (root / K) (fun y => u (y, t))) x‖ →
          ∃ j : ℤ, 4 * M ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ root / K ∧
            ∃ q ∈ Ioc r t,
              periodicDyadicScale j * (∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun y => u (y, q)) k) = δ ^ 2 ∧
              (∀ i : ℤ, 4 * M ≤ periodicDyadicScale i → periodicDyadicScale i ≤ root / K → ∀ v ∈ Ico r q,
                periodicDyadicScale i * (∑ k ∈ periodicDyadicBandModes i, velocityModeEnergy (fun y => u (y, v)) k) < δ ^ 2) ∧
              hu.HasAnnularHeatSourceBundle (periodicDyadicScale j) δ r q) ∧
       (∀ b < T, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
         let e := exits n
         let M := max 0 (floor (pick n))
         ∀ {a q : ℝ}, r ≤ a → a ≤ q → q ≤ e.time → q ≤ b →
           lower (pick n) * |e.transition.floorLowLowBandMarkedWork hu M e.chartRegistry.packets
             (floorTaylorQueueMarks e.taylorActive) a q| ≤ ε ∧
           (e.transition.second = false →
             lower (pick n) * |e.transition.floorLowLowWork hu M a q| ≤ ε)) ∧
       (∃ receiverPayment > (0 : ℝ), (dissipationMeasure T ν 0 u (Ioo r T)).toReal < receiverPayment ∧
        ∀ b ∈ Ico r T, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
         let e := exits n
         let M := max 0 (floor (pick n))
         let η := (M ^ 6)⁻¹
         let energy (t : ℝ) := ∑ k ∈ periodicFloorReceiverModes M, velocityModeEnergy (fun x => u (x, t)) k
         ((∀ {a q : ℝ}, r ≤ a → a ≤ q → q ≤ e.time →
           lower (pick n) * |e.transition.floorLowLowWork hu M a q| ≤ ε ∧
           (∀ (auxiliary : PeriodicFramePhase → ℝ) (hb' : Measurable auxiliary) (hb₁' : ∀ z, |auxiliary z| ≤ 1),
             lower (pick n) * |e.transition.floorPatchedNearReceiverWork u M auxiliary hb' hb₁' a q| ≤ ε) ∧
           (∀ {K' : Finset ℤ}, e.shells ⊆ K' →
             ∀ (auxiliary : PeriodicFramePhase → ℝ) (hb' : Measurable auxiliary) (hb₁' : ∀ z, |auxiliary z| ≤ 1),
               (∀ k ∉ K', ∀ z : PacketTorus × WaveVector, auxiliary (k, z) = 0) →
               (lower (pick n) * |e.transition.floorPatchedOldReceiverWork u M none auxiliary hb' hb₁' a q -
                 e.transition.floorPatchedLowInputReceiverWork u M auxiliary hb' hb₁' a q| ≤ ε) ∧
               ((∀ k x n, auxiliary (k, (x, -n)) = auxiliary (k, (x, n))) →
                 lower (pick n) * e.transition.sumAbsFloorPatchedInputWork u M auxiliary hb' hb₁' a q ≤ ε))) ∧
          (∃ K : Finset ℤ, e.shells ⊆ K ∧ ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀,
            let auxiliary := e.floorInputHullMask basePoint K A
            ∃ hb' : Measurable auxiliary, ∃ hb₁' : ∀ z, |auxiliary z| ≤ 1,
              e.transition.FloorLowLowPatchedBalance hu M auxiliary hb' hb₁' e.chartRegistry.packets
                (floorTaylorQueueMarks e.taylorActive) ∧
              ∀ {a q : ℝ}, r ≤ a → a ≤ q → q ≤ e.time →
                lower (pick n) * e.transition.sumAbsFloorPatchedBalance hu M auxiliary hb' hb₁'
                  e.chartRegistry.packets (floorTaylorQueueMarks e.taylorActive) a q ≤ ε) ∧
          ((charge / 8 ≤ lower (pick n) * e.transition.floorTransportResidualWork M u r e.time ∧
            ∃ bound > (0 : ℝ), ∃ gap > (0 : ℝ), ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
              ∃ records : Finset FloorTaylorEvent, records.card ≤ 2 ^ (ownershipRegistryInputLabels J).card ∧
                (∀ x ∈ records, x.1 ⊆ ownershipRegistryInputLabels J ∧ x.2 ∈ Ioc r (w (terminal n)).paid.right ∧
                  hu.ownershipInputClusterPower x.1 x.2 = frontier ∧ ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
                e.transition.FloorTransportCrossing hu M r e.time (charge / 16 / lower (pick n)) bound gap frontier J records ∧
                ∃ t ∈ Ioo r e.time, |e.transition.floorTransportResidualWork M u r t| = charge / 16 / lower (pick n) ∧
                  (∀ v ∈ Ico r t, |e.transition.floorTransportResidualWork M u r v| < charge / 16 / lower (pick n)) ∧
                  ∀ active : Finset FloorTaylorEvent,
                    e.transition.FloorTransportAdmission hu M (floor (pick n)) (B * lower (pick n)) r t gap frontier J records active) ∨
            e.transition.AboveFloorCrossing hu M r e.time (charge / 16 / lower (pick n)) e.aboveFloorRegistry.bound
              e.aboveFloorRegistry.frontier e.aboveFloorRegistry.input_gap e.aboveFloorRegistry.packets e.aboveFloorRegistry.records)) ∨
         ∃ t ∈ Ioo b e.time, energy t = η ^ 2 ∧ (∀ v ∈ Ico r t, energy v < η ^ 2) ∧
           b < ownershipHeatWindowStart ν 1 (Real.sqrt M * η) (Real.sqrt M * η) M r t ∧
           hu.HasFloorReceiverHeatPackets M η r t ∧ hu.HasFloorReceiverInputRecord M η r t receiverPayment) ∧
       ∃ transportPayment > (0 : ℝ), (dissipationMeasure T ν 0 u (Ioo r T)).toReal < transportPayment ∧
       (dissipationMeasure T ν 0 u (Ioo r T)).toReal < affineFramePayment ν 2 1 ∧
       ∀ b < T, ∀ᶠ n in atTop,
        (∀ {t : ℝ}, r ≤ t → ∀ D : Finset WaveVector,
          (∀ i ∈ D, B * lower (pick n) < 8 * frequencyMagnitude i) →
          (exits n).frontier / 2 ≤ ∑ i ∈ D, frequencyMagnitude i ^ 2 * velocityModeEnergy (fun x => u (x, t)) i →
          b < t) ∧
        (exits n).HasStagedAboveFloorRoute b transportPayment ∧
        (exits n).HasStagedTransportRoute b transportPayment

set_option maxHeartbeats 5500000 in
private theorem SolvesOn.exists_diagonal_recurrent_bandExits_after_with_seeds
    {T ν R ledgerEnd : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} {basePoint : Space}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) (hR : 1 < R) (hledger : ledgerEnd ∈ Ico 0 T)
    (w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u basePoint)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hleft : Tendsto (fun n => (w n).paid.left) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop)
    (m : ℕ) (hm : 0 < m)
    (seedSet : ℝ → Finset WaveVector → Finset WaveVector)
    (hseedSet : ∀ a ≥ (1 : ℝ), ∀ D : Finset WaveVector, (0 : WaveVector) ∉ D →
      (∀ k ∈ D, 4 * (a ^ (5 / 9 : ℝ) / 4) < frequencyMagnitude k ∧
        frequencyMagnitude k < 768 * (R * a)) →
      D ⊆ seedSet a D ∧ (0 : WaveVector) ∉ seedSet a D ∧
      (∀ k ∈ seedSet a D, 4 * (a ^ (5 / 9 : ℝ) / 4) < frequencyMagnitude k ∧
        frequencyMagnitude k < 768 * (R * a))) :
    hu.DiagonalRecurrentBandExitsAfter (R := R) (ledgerEnd := ledgerEnd) w roots shell seedSet := by
  classical
  delta SolvesOn.DiagonalRecurrentBandExitsAfter
  intro scale lower floor detector B charge
  have hR₀ := zero_lt_one.trans hR
  have hdetector : 0 < detector := div_pos (div_pos (fourierFrontierEnergy_pos hν) hR₀) (by norm_num)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hcharge : 0 < charge := div_pos hdetector (by norm_num)
  obtain ⟨C, hC, testConstant, htest, aboveTestConstant, haboveTest, hexit⟩ :=
    hu.exists_recurrentBlockBandExit_of_small_tail_with_taylor_tolerance hν hu₀ hmean
  let payment := ν * (charge / 4) / (C * (B ^ 2 * Real.sqrt B) * Real.sqrt detector)
  have hpayment : 0 < payment := by dsimp only [payment]; positivity
  have haffinePayment : 0 < affineFramePayment ν 2 1 := affineFramePayment_pos hν (by norm_num) zero_lt_one
  have hT := hledger.1.trans_lt hledger.2
  obtain ⟨r₀, hr₀, htail₀⟩ := exists_reset_dissipation_lt hu hν.le hT (lt_min hpayment haffinePayment) 0
  let r := max r₀ ((ledgerEnd + T) / 2)
  have hmid₀ : ledgerEnd < (ledgerEnd + T) / 2 := by linarith only [hledger.2]
  have hmidT : (ledgerEnd + T) / 2 < T := by linarith only [hledger.2]
  have hr : r ∈ Ico 0 T := ⟨hr₀.1.trans (le_max_left _ _), max_lt hr₀.2 hmidT⟩
  have hrlate : ledgerEnd < r := hmid₀.trans_le (le_max_right _ _)
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  have htail : (μ (Ioo r T)).toReal < min payment (affineFramePayment ν 2 1) :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Ioo_subset_Ioo_left (le_max_left r₀ _)))).trans_lt htail₀
  obtain ⟨rawPick, hrawPick, hrawLower, hraw⟩ :=
    exists_diagonal_recurrent_mask_blocks_after_fixed_reset hu w hchrono hscale hleft hR roots shell hroots hvisit
      (θ := 5 / 9) (by norm_num) (by norm_num) hr
  have hchoose (n : ℕ) := (hraw n).2.2
  choose rawVisits hrawCard rawTerminal hrawMem hrawBlock using hchoose
  have hrawTerm : Tendsto rawTerminal atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [tendsto_atTop.mp ((hroots.comp hrawPick).tendsto_atTop) k] with n hn
    exact hn.trans (hrawBlock n (rawTerminal n) (hrawMem n)).1.1
  let resetBudget := detector / 4
  have hresetBudget : 0 < resetBudget := div_pos hdetector (by norm_num)
  have hsmall := (tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1))).2 resetBudget hresetBudget
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hsmall
  have hnext (i : ℕ) : ∃ j : ℕ, i < j ∧ rawTerminal i < rawTerminal j := by
    have hev : ∀ᶠ j : ℕ in atTop, i < j ∧ rawTerminal i < rawTerminal j := by
      filter_upwards [eventually_ge_atTop (i + 1), tendsto_atTop.mp hrawTerm (rawTerminal i + 1)] with j hij hterm
      exact ⟨hij, hterm⟩
    exact hev.exists
  choose next hnext' using hnext
  let subseq : ℕ → ℕ := Nat.rec n₀ (fun _ i => next i)
  have hstep (n : ℕ) : subseq n < subseq (n + 1) ∧
      rawTerminal (subseq n) < rawTerminal (subseq (n + 1)) := hnext' (subseq n)
  have hsub : StrictMono subseq := strictMono_nat_of_lt_succ fun n => (hstep n).1
  let pick := rawPick ∘ subseq
  let visits := rawVisits ∘ subseq
  let terminal := rawTerminal ∘ subseq
  have hp : StrictMono pick := hrawPick.comp hsub
  have hterm : StrictMono terminal := strictMono_nat_of_lt_succ fun n => (hstep n).2
  have hLower : Tendsto (lower ∘ pick) atTop atTop := hrawLower.comp hsub.tendsto_atTop
  have hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T) := by
    apply tendsto_order.mpr
    refine ⟨?_, ?_⟩
    · intro b hb
      exact ((tendsto_order.mp hleft).1 b hb).mono fun n hn => hn.trans (w n).paid.leftLtRight
    · intro b hb
      exact Eventually.of_forall fun n => (w n).paid.rightLtTerminal.trans hb
  have hterminal : Tendsto (fun n => (w (terminal n)).paid.right) atTop (𝓝 T) := hright.comp hterm.tendsto_atTop
  have hnsub (n : ℕ) : n ≤ subseq n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hstep n).1)
  have hcard (n : ℕ) : n + 1 ≤ (visits n).card :=
    (Nat.succ_le_succ (hnsub n)).trans_eq (hrawCard (subseq n)).symm
  have hmem (n : ℕ) : terminal n ∈ visits n := hrawMem (subseq n)
  have hreset (n : ℕ) : lower (pick n) * highVelocityEnergy (fun x => u (x, r)) (floor (pick n)) <
      ((2 : ℝ)⁻¹) ^ (subseq n) := (hraw (subseq n)).2.1
  have hgap : resetBudget + 2 * charge < detector := by dsimp only [resetBudget, charge]; linarith only [hdetector]
  let tolerance (n : ℕ) := (charge / 32 / lower (pick n)) * ((2 : ℝ)⁻¹) ^ n
  have hExit (n : ℕ) : ∃ e : RecurrentBlockBandExit hu r (w (terminal n)).paid.right
      (lower (pick n)) B (floor (pick n)) charge detector testConstant aboveTestConstant
      (seedSet (lower (pick n)) ((visits n).biUnion fun j => (w j).output)), e.taylorTolerance = tolerance n := by
    obtain ⟨_, hlate, _, hband, hfloor⟩ := hrawBlock (subseq n) (terminal n) (hmem n)
    have hone : 1 ≤ scale (roots (pick n)) := by
      change 1 ≤ (w (roots (pick n))).paid.scale
      rw [(w (roots (pick n))).scaleEq]
      exact one_le_pow₀ (w (roots (pick n))).parameterGeOne
    have hlower : 1 ≤ lower (pick n) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR.le) hone
    have hreset' : lower (pick n) * highVelocityEnergy (fun x => u (x, r)) (floor (pick n)) ≤ resetBudget :=
      ((hreset n).trans (hn₀ (subseq n) (hsub.monotone (Nat.zero_le n)))).le
    have hlower₀ := zero_lt_one.trans_le hlower
    have htol : 0 < tolerance n := by dsimp only [tolerance]; positivity
    have htolLe : tolerance n ≤ charge / 32 / lower (pick n) :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    let D := (visits n).biUnion fun j => (w j).output
    have hD : (w (terminal n)).output ⊆ D := fun _ hv => Finset.mem_biUnion.mpr ⟨terminal n, hmem n, hv⟩
    have hD₀ : (0 : WaveVector) ∉ D := by
      intro hz
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hz
      have hfreq := (w j).aboveResetCutoff 0 hj
      simp only [frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hfreq
      exact (not_lt_of_ge (pow_nonneg (zero_le_one.trans (w j).parameterGeOne) _)) hfreq
    have hDBand : ∀ v ∈ D, 4 * floor (pick n) < frequencyMagnitude v ∧
        frequencyMagnitude v < 768 * (R * lower (pick n)) := by
      intro v hv
      obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨_, _, _, hjband, hjfloor⟩ := hrawBlock (subseq n) j hj
      exact ⟨hjfloor.trans_lt ((w j).aboveResetCutoff v hv),
        ((w j).belowOutputCutoff v hv).trans_le (mul_le_mul_of_nonneg_left hjband (by norm_num))⟩
    obtain ⟨hSub, hSeed₀, hSeedBand⟩ := hseedSet (lower (pick n)) hlower D hD₀ hDBand
    exact hexit (w (terminal n)) hr.1 (hlate.trans (w (terminal n)).paid.leftLtRight)
      hlower hR₀ hcharge hband hfloor hreset' _ (hD.trans hSub) hSeed₀ hSeedBand
      m hm (tolerance n) htol htolLe hgap (htail.trans_le (min_le_left _ _))
  let exits (n : ℕ) := Classical.choose (hExit n)
  have htolerance (n : ℕ) : lower (pick n) * (2 * (exits n).taylorTolerance) = (charge / 16) * ((2 : ℝ)⁻¹) ^ n := by
    have heq : (exits n).taylorTolerance = tolerance n := Classical.choose_spec (hExit n)
    have hroot := zero_lt_one.trans_le (exits n).scale_ge_one
    rw [heq]
    dsimp only [tolerance]
    field_simp [hroot.ne']
    ring
  have hmarkedBudget (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      let e := exits n
      let root := lower (pick n)
      let M := max 0 (floor (pick n))
      ∀ {a b : ℝ}, r ≤ a → a ≤ b → b ≤ e.time →
        let marks := floorTaylorQueueMarks e.taylorActive
        let chartMarked (part : FloorChartContribution) := e.transition.floorChartMarkedWork hu part M
          e.taylorChart.center e.taylorChart.cutoff e.chartRegistry.packets marks a b
        let lowMarked := e.transition.floorLowLowBandMarkedWork hu M e.chartRegistry.packets marks a b
        root * |e.transition.floorTaylorMarkedWork hu M e.taylorChart.center e.taylorChart.cutoff
          e.taylorRegistry.packets marks a b| ≤ ε ∧
        root * |chartMarked .affine| ≤ ε ∧
        root * |lowMarked - chartMarked .exterior| ≤ ε ∧
        (e.transition.second = false →
          root * |e.floorTaylorWork a b| ≤ ε ∧
          root * |e.transition.floorChartWork .affine M u e.taylorChart.center e.taylorChart.cutoff a b| ≤ ε ∧
          root * |e.transition.floorLowLowWork hu M a b - chartMarked .exterior| ≤ ε ∧
          root * |e.transition.floorLowLowWork hu M a b - lowMarked| ≤ ε) := by
    obtain ⟨Ctaylor, hCtaylor, hmarkedTaylor⟩ := exists_recurrentBlockBandExit_markedTaylor_decay_bound
    obtain ⟨Caffine, hCaffine, hmarkedAffine⟩ := exists_recurrentBlockBandExit_markedAffine_decay_bound
    let C := max Ctaylor Caffine
    have hC : 0 ≤ C := hCtaylor.le.trans (le_max_left _ _)
    let budget := (μ (Ioo r T)).toReal
    let coefficient := C * Real.sqrt detector * budget
    have hlim : Tendsto (fun n => coefficient * lower (pick n) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hLower).const_mul coefficient
    have hsmall := (tendsto_order.mp hlim).2 _ (mul_pos hν (div_pos hε (by norm_num : (0 : ℝ) < 4)))
    have htolLim : Tendsto (fun n : ℕ => (charge / 16) * ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (charge / 16)
    have htolSmall := (tendsto_order.mp htolLim).2 _ (div_pos hε (by norm_num : (0 : ℝ) < 12))
    filter_upwards [tendsto_atTop.mp hLower (16 : ℝ), hsmall, htolSmall] with n hn hsmalln htolsn
    intro e root M a b ha hab hb marks chartMarked lowMarked
    have hroot : 0 < root := zero_lt_one.trans_le e.scale_ge_one
    have hcut : M ≤ root ^ (5 / 9 : ℝ) := by
      rw [show M = (1 / 4 : ℝ) * root ^ (5 / 9 : ℝ) from recurrent_floor_eq_rpow_mul hroot.le]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hroot.le _) (by norm_num)
    have hcutTaylor := hcut.trans (Real.rpow_le_rpow_of_exponent_le e.scale_ge_one
      (by norm_num : (5 / 9 : ℝ) ≤ 3 / 5))
    have hM := one_le_recurrent_floor_of_scale_ge16 hn
    have hs := (w (terminal n)).paid.rightLtTerminal
    let taylorMarked := e.transition.floorTaylorMarkedWork hu M e.taylorChart.center e.taylorChart.cutoff
      e.taylorRegistry.packets marks a b
    have howned : Ioc a b ⊆ Ioo r T := fun t ht =>
      ⟨ha.trans_lt ht.1, (ht.2.trans hb).trans_lt (e.time_mem.2.trans (w (terminal n)).paid.rightLtTerminal)⟩
    have hpayBound : (μ (Ioc a b)).toReal ≤ budget :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono howned)
    have hscaleEq : root * root ^ (-(7 / 6 : ℝ)) = root ^ (-(1 / 6 : ℝ)) := by
      calc
        _ = root ^ (1 : ℝ) * root ^ (-(7 / 6 : ℝ)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hroot]; norm_num
    have hspent (spent : ℝ)
        (hpayment : ν * |spent| ≤ C * Real.sqrt detector * root ^ (-(7 / 6 : ℝ)) * (μ (Ioc a b)).toReal) :
        root * |spent| ≤ ε / 4 := by
      apply le_of_mul_le_mul_left _ hν
      calc
        ν * (root * |spent|) = root * (ν * |spent|) := by ring
        _ ≤ root * (C * Real.sqrt detector * root ^ (-(7 / 6 : ℝ)) * (μ (Ioc a b)).toReal) :=
          mul_le_mul_of_nonneg_left hpayment hroot.le
        _ = C * Real.sqrt detector * root ^ (-(1 / 6 : ℝ)) * (μ (Ioc a b)).toReal := by
          rw [show root * (C * Real.sqrt detector * root ^ (-(7 / 6 : ℝ)) * (μ (Ioc a b)).toReal) =
            C * Real.sqrt detector * (root * root ^ (-(7 / 6 : ℝ))) * (μ (Ioc a b)).toReal by ring, hscaleEq]
        _ ≤ coefficient * root ^ (-(1 / 6 : ℝ)) := by
          calc
            _ ≤ C * Real.sqrt detector * root ^ (-(1 / 6 : ℝ)) * budget :=
              mul_le_mul_of_nonneg_left hpayBound (by positivity)
            _ = _ := by dsimp only [coefficient]; ring
        _ ≤ _ := hsmalln.le
    have htaylorFor (J : Finset OwnershipSpatialSourceIndex) :
        root * |e.transition.floorTaylorMarkedWork hu M e.taylorChart.center e.taylorChart.cutoff J marks a b| ≤ ε / 4 := by
      apply hspent
      refine (hmarkedTaylor e hν hr.1 hs hdetector hM hcutTaylor J marks ha hab hb).trans ?_
      have hpow : root ^ (-(13 / 10 : ℝ)) ≤ root ^ (-(7 / 6 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le e.scale_ge_one (by norm_num)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right (show Ctaylor ≤ C from le_max_left _ _) (Real.sqrt_nonneg _))
          hpow (Real.rpow_nonneg hroot.le _) (by positivity)) ENNReal.toReal_nonneg
    have htaylor : root * |taylorMarked| ≤ ε / 4 := htaylorFor e.taylorRegistry.packets
    let chartTaylor := e.transition.floorTaylorMarkedWork hu M e.taylorChart.center e.taylorChart.cutoff
      e.chartRegistry.packets marks a b
    have hchartTaylor : root * |chartTaylor| ≤ ε / 4 := htaylorFor e.chartRegistry.packets
    have haffine : root * |chartMarked .affine| ≤ ε / 4 := by
      apply hspent
      refine (hmarkedAffine e hν hr.1 hs hdetector hM hcut ha hab hb).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hroot.le _))
        ENNReal.toReal_nonneg
    have htol : root * (2 * e.taylorTolerance) ≤ ε / 12 := (htolerance n).le.trans htolsn.le
    have hKM (k : ℤ) (hk : k ∈ e.shells) : M ≤ periodicDyadicScale k :=
      max_le (periodicDyadicScale_pos k).le ((e.shell_range k).mp hk).2.1
    have hlowMarked : lowMarked = chartMarked .affine + chartTaylor + chartMarked .exterior :=
      (e.transition.floorLowLowMarkedWork_eq_band hu hKM e.chartRegistry.packets marks).symm.trans
        (e.transition.floorLowLowMarkedWork_eq_chartSum (M := M) hu e.taylorChart e.chartRegistry.packets marks
          hr.1 ha hab (hb.trans e.time_mem.2.le) hs)
    have hexterior : root * |lowMarked - chartMarked .exterior| ≤ ε := by
      rw [hlowMarked, add_sub_cancel_right]
      have h := mul_le_mul_of_nonneg_left (abs_add_le (chartMarked .affine) chartTaylor) hroot.le
      rw [mul_add] at h
      linarith only [h, haffine, hchartTaylor, hε]
    refine ⟨htaylor.trans (by linarith), haffine.trans (by linarith), hexterior, fun hsecond => ⟨?_, ?_, ?_, ?_⟩⟩
    · have h := mul_le_mul_of_nonneg_left
        (e.abs_floorTaylorWork_le_marked_add_tolerance hr.1 hs hsecond ha hab hb) hroot.le
      change root * |e.floorTaylorWork a b| ≤ root * (2 * e.taylorTolerance + |taylorMarked|) at h
      rw [mul_add] at h
      linarith only [h, htol, htaylor, hε]
    · have huwork := e.abs_floorChartUnmarkedWork_le .affine hr.1 hs hsecond ha hab hb
      let work := e.transition.floorChartWork .affine M u e.taylorChart.center e.taylorChart.cutoff a b
      change |work - chartMarked .affine| ≤ 2 * e.taylorTolerance at huwork
      have h : |work| ≤ 2 * e.taylorTolerance + |chartMarked .affine| := by
        rw [← sub_add_cancel work (chartMarked .affine)]
        exact (abs_add_le _ _).trans (add_le_add huwork le_rfl)
      have h := mul_le_mul_of_nonneg_left h hroot.le
      rw [mul_add] at h
      linarith only [h, htol, haffine, hε]
    · let work := e.transition.floorLowLowWork hu M a b
      let exterior := chartMarked .exterior
      let byMarked := taylorMarked + chartMarked .affine + exterior
      have h := e.abs_floorLowLowWork_sub_marked_le hν.le hr.1 hs hM hsecond ha hab hb
      change |work - byMarked| ≤ 3 * (2 * e.taylorTolerance) at h
      have hsum : |work - exterior| ≤ 3 * (2 * e.taylorTolerance) + |taylorMarked| + |chartMarked .affine| := by
        rw [show work - exterior = (work - byMarked) + taylorMarked + chartMarked .affine by dsimp only [byMarked]; ring]
        exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add h le_rfl) le_rfl)
      have hsum := mul_le_mul_of_nonneg_left hsum hroot.le
      rw [mul_add, mul_add, mul_left_comm root 3] at hsum
      linarith only [hsum, htol, htaylor, haffine, hε]
    · let work := e.transition.floorLowLowWork hu M a b
      let byMarked := taylorMarked + chartMarked .affine + chartMarked .exterior
      have hwork : |work - byMarked| ≤ 3 * (2 * e.taylorTolerance) :=
        e.abs_floorLowLowWork_sub_marked_le hν.le hr.1 hs hM hsecond ha hab hb
      have hdiff : work - lowMarked = (work - byMarked) + taylorMarked + (-chartTaylor) := by
        rw [hlowMarked]
        dsimp only [byMarked]
        ring
      have hsum : |work - lowMarked| ≤ 3 * (2 * e.taylorTolerance) + |taylorMarked| + |chartTaylor| := by
        rw [hdiff]
        refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
        rw [abs_neg]
        exact add_le_add (add_le_add hwork le_rfl) le_rfl
      have hsum := mul_le_mul_of_nonneg_left hsum hroot.le
      rw [mul_add, mul_add, mul_left_comm root 3] at hsum
      linarith only [hsum, htol, htaylor, hchartTaylor, hε]
  have hfull {root work marked : ℝ} (hroot : 0 ≤ root) :
      root * |work| ≤ root * |work - marked| + root * |marked| := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by simpa only [sub_add_cancel] using abs_add_le (work - marked) marked) hroot
  refine ⟨testConstant, htest, aboveTestConstant, haboveTest, r, hr, hrlate, pick, hp, hLower, visits, terminal,
    hterm, hterminal, ?_, exits, htolerance, ?_, ?_, hmarkedBudget, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨hcard n, hmem n, ?_, (hreset n).trans_le ?_⟩
    · intro j hj
      obtain ⟨hj, hjleft, hjright, _, _⟩ := hrawBlock (subseq n) j hj
      exact ⟨hj, hjleft, hjright⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hnsub n)
      rw [hd, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  · filter_upwards [tendsto_atTop.mp hLower (16 : ℝ)] with n hn
    let e := exits n
    have hroot : 1 ≤ lower (pick n) := e.scale_ge_one
    exact e.shortTaylorPartition_of_small_tail hν hr.1 (w (terminal n)).paid.rightLtTerminal
      (one_le_recurrent_floor_of_scale_ge16 hn)
      (recurrent_floor_cube_le_sq hroot) (by norm_num) zero_lt_one (htail.trans_le (min_le_right _ _))
  · intro n e M marks transportMarks packets a b ha hab hb
    have hroot : 0 ≤ lower (pick n) := zero_le_one.trans e.scale_ge_one
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (e.transport_localized_balance ha hab hb) hroot).trans_eq (htolerance n)
    · intro hstable
      refine (mul_le_mul_of_nonneg_left (e.abs_transportWork_sub_localized_le_of_unmarked_within_tolerance
        hr.1 (w (terminal n)).paid.rightLtTerminal ha hab hb hstable) hroot).trans_eq ?_
      change lower (pick n) * (2 * (charge / 16 / lower (pick n)) + 2 * (exits n).taylorTolerance) = _
      rw [mul_add, htolerance n]
      congr 1
      have hscale : lower (pick n) ≠ 0 := (zero_lt_one.trans_le e.scale_ge_one).ne'
      field_simp [hscale]
      ring
    · intro hsecond chartWork
      refine ⟨?_, ?_⟩
      · refine (mul_le_mul_of_nonneg_left
          (e.sum_abs_unmarked_floorChartWork_le hr.1 (w (terminal n)).paid.rightLtTerminal hsecond ha hab hb) hroot).trans_eq ?_
        rw [mul_left_comm, htolerance n]
      · refine (mul_le_mul_of_nonneg_left (e.transport_marked_residual_small hsecond ha hab hb) hroot).trans_eq ?_
        change lower (pick n) * (exits n).taylorTolerance = _
        linear_combination (1 / 2 : ℝ) * htolerance n
  · intro ε hε
    have hε₃ : 0 < ε / 3 := div_pos hε (by norm_num)
    filter_upwards [tendsto_atTop.mp hLower (16 : ℝ), hmarkedBudget (ε / 3) hε₃] with n hn hmark
    intro e root M
    have hroot : 0 < root := zero_lt_one.trans_le e.scale_ge_one
    have hM : 1 ≤ M := one_le_recurrent_floor_of_scale_ge16 hn
    obtain ⟨R₀, hR₀, htrunc⟩ := hu.exists_root_mul_floorPatchedOldReceiverWork_sub_low_le hν hM hroot.le hε
    let budget := (μ (Ioo r T)).toReal
    have hbudget : 0 ≤ budget := ENNReal.toReal_nonneg
    let η := ν * (ε / 3) / (root * (1 + budget))
    have hη : 0 < η := by dsimp only [η]; positivity
    have hcap : root * (η * budget) ≤ ν * (ε / 3) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) hη.le) hroot.le).trans_eq ?_
      dsimp only [η]
      field_simp [hroot.ne', (by positivity : 0 < 1 + budget).ne']
    obtain ⟨K, hK, A₀, hA₀, herror⟩ := e.exists_floorInputHullMask_localization_error basePoint hν hη
    refine ⟨R₀, hR₀, K, hK, A₀, hA₀, fun A hA => ?_⟩
    obtain ⟨hb', hb₁', hbalance, hwhole, hbound⟩ := herror A hA
    have hb := periodicFloorPatchedMask_measurable M e.transition.maskMeasurable hb'
    have hb₁ := periodicFloorPatchedMask_abs_le_one M e.transition.maskBound hb₁'
    refine ⟨hb', hb₁', hbalance, ?_, ?_⟩
    · intro R hR a q ha haq hqe
      exact htrunc R hR e.transition hK (e.floorInputHullMask basePoint K A) hb' hb₁'
        (e.floorInputHullMask_supported basePoint K A) (hr.1.trans ha) haq
        (hqe.trans_lt (e.time_mem.2.trans (w (terminal n)).paid.rightLtTerminal))
    intro a q ha haq hqe hsecond
    let marked := e.transition.floorLowLowBandMarkedWork hu M e.chartRegistry.packets
      (floorTaylorQueueMarks e.taylorActive) a q
    let localized := e.transition.floorLowLowLocalizedMarkedWork hu M e.chartRegistry.packets
      (floorTaylorQueueMarks e.taylorActive) (periodicFloorPatchedMask M e.transition.mask (e.floorInputHullMask basePoint K A)) hb hb₁ a q
    let work := e.transition.floorLowLowWork hu M a q
    have hqT := hqe.trans_lt (e.time_mem.2.trans (w (terminal n)).paid.rightLtTerminal)
    have hsub : Ioc a q ⊆ Ioo r T := fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans_lt hqT⟩
    have hpay : (μ (Ioc a q)).toReal ≤ budget :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    have hspend (x : ℝ) (hx : ν * |x| ≤ η * (μ (Ioc a q)).toReal) : root * |x| ≤ ε / 3 := by
      apply le_of_mul_le_mul_left _ hν
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left hpay hη.le)) hroot.le).trans hcap
    have hlocal : root * |marked - localized| ≤ ε / 3 := hspend _ (hbound (hr.1.trans ha) haq hqT)
    have hremainder : root * |work - marked| ≤ ε / 3 := ((hmark ha haq hqe).2.2.2 hsecond).2.2.2
    have htriangle := mul_le_mul_of_nonneg_left (abs_sub_le work marked localized) hroot.le
    rw [mul_add] at htriangle
    have hdiff : root * |work - localized| ≤ 2 * (ε / 3) := by linarith only [htriangle, hremainder, hlocal]
    refine ⟨hdiff.trans (by linarith only [hε]), ?_⟩
    rw [e.transition.floorLowLowLocalizedMarkedWork_eq_patched hu hK (e.floorInputHullMask basePoint K A) hb' hb₁'
      (e.floorInputHullMask_supported basePoint K A) e.chartRegistry.packets (floorTaylorQueueMarks e.taylorActive)]
    let localizedFull := e.transition.floorLowLowLocalizedWork hu M (e.floorInputHullMask basePoint K A) hb' hb₁' a q
    have htotal : root * |work - localizedFull| ≤ ε / 3 := hspend _ (hwhole (hr.1.trans ha) haq hqT)
    have hunmarked := mul_le_mul_of_nonneg_left (abs_sub_le localizedFull work localized) hroot.le
    rw [mul_add, abs_sub_comm localizedFull work] at hunmarked
    exact hunmarked.trans (by linarith only [htotal, hdiff])
  · intro ε hε
    obtain ⟨Λ, _, hbounds⟩ := hu.exists_recurrent_lowFrequency_affine_reset_scale_mul
      (θ := 5 / 9) (κ := 1 / 4) (R := 1) hν.le hr (by norm_num) (by norm_num) (by norm_num) hε
    filter_upwards [tendsto_atTop.mp hLower Λ] with n hn
    intro e root M t ht U center
    have hcutoff : M = (1 / 4 : ℝ) * root ^ (5 / 9 : ℝ) := recurrent_floor_eq_rpow_mul (zero_le_one.trans e.scale_ge_one)
    have hregular : t ∈ Ico 0 T :=
      ⟨hr.1.trans ht.1, ht.2.trans_lt (e.time_mem.2.trans (w (terminal n)).paid.rightLtTerminal)⟩
    obtain ⟨_, hbound⟩ := hbounds root hn
    rw [← hcutoff] at hbound
    obtain ⟨hdiv, hstrain, hrem⟩ := hbound t hregular center
    refine ⟨hdiv, hstrain, fun x hx hχ => ?_⟩
    have hdist : ‖x - center‖ ≤ 1 / root := by
      simpa only [one_div] using e.taylorChart.cutoffRadius t ⟨ht.1, ht.2.trans e.time_mem.2.le⟩ x hx hχ
    simpa only [spatialAffineRemainder, add_sub_cancel] using hrem x hdist
  · intro c₀ hc₀ δ hδ
    have hmean₀ : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
    obtain ⟨K₀, hK₀, hbundle⟩ := hu.exists_annular_source_bundle_of_strain_hit
      (θ := 5 / 9) hν hmean₀ (by norm_num) (by norm_num) hc₀ hδ
    refine ⟨K₀, hK₀, fun K hK => ?_⟩
    obtain ⟨Λ, _, hhit⟩ := hbundle K hK r hr
    filter_upwards [tendsto_atTop.mp hLower Λ] with n hn
    intro e root M t ht x hstrain
    have hcutoff : 4 * M = root ^ (5 / 9 : ℝ) := by
      rw [show M = (1 / 4 : ℝ) * root ^ (5 / 9 : ℝ) from recurrent_floor_eq_rpow_mul (zero_le_one.trans e.scale_ge_one)]
      ring
    rw [hcutoff]
    exact hhit root hn t ⟨ht.1, ht.2.trans_lt (e.time_mem.2.trans (w (terminal n)).paid.rightLtTerminal)⟩ x hstrain
  · intro b hb ε hε
    have hhalf : 0 < ε / 2 := half_pos hε
    have hprefix := hu.eventually_floorLowLowBandMarkedWork_small_on_prefix hν hr.1 hLower
      (fun n => (w (terminal n)).paid.rightLtTerminal) exits hb hhalf
    filter_upwards [hprefix, hmarkedBudget (ε / 2) hhalf] with n hsmall hmark
    intro e M a q ha haq hqe hqb
    have hnorm := hsmall ha haq hqe hqb
    refine ⟨hnorm.trans (by linarith only [hε]), fun hsecond => ?_⟩
    let marked := e.transition.floorLowLowBandMarkedWork hu M e.chartRegistry.packets
      (floorTaylorQueueMarks e.taylorActive) a q
    let work := e.transition.floorLowLowWork hu M a q
    have herror := ((hmark ha haq hqe).2.2.2 hsecond).2.2.2
    change lower (pick n) * |work - marked| ≤ ε / 2 at herror
    change lower (pick n) * |marked| ≤ ε / 2 at hnorm
    have h := hfull (work := work) (marked := marked) (zero_le_one.trans e.scale_ge_one)
    linarith only [h, herror, hnorm]
  · refine ⟨payment, hpayment, htail.trans_le (min_le_left _ _), ?_⟩
    intro b hb ε hε
    let δ := min (ε / 16) (charge / 16)
    have hδ : 0 < δ := lt_min (div_pos hε (by norm_num)) (div_pos hcharge (by norm_num))
    have hδε : δ ≤ ε / 16 := min_le_left _ _
    have hδcharge : δ ≤ charge / 16 := min_le_right _ _
    have hδε' : δ ≤ ε := hδε.trans (by linarith only [hε])
    have hmean₀ : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
    have hreceiver := hu.eventually_floorReceiver_first_crossing_or_small hν hmean₀ hr.1 hLower
      (fun n => (w (terminal n)).paid.rightLtTerminal) exits hb.1 hb.2 hδ hpayment
    filter_upwards [hreceiver] with n hroute
    intro e M η energy
    rcases hroute with hsmall | hhit
    · left
      let root := lower (pick n)
      have hroot : 0 < root := zero_lt_one.trans_le e.scale_ge_one
      have hregular : e.time < T := e.time_mem.2.trans (w (terminal n)).paid.rightLtTerminal
      refine ⟨?_, ?_, ?_⟩
      · intro a q ha haq hqe
        obtain ⟨_, hraw, hnear, hshift⟩ := hsmall ha haq hqe
        refine ⟨hraw.trans hδε',
          fun auxiliary hb' hb₁' => (hnear auxiliary hb' hb₁').trans hδε',
          fun {K'} hK' auxiliary hb' hb₁' haux => by
            obtain ⟨hreceiver, hinputs⟩ := hshift hK' auxiliary hb' hb₁' haux
            exact ⟨hreceiver.trans hδε', fun hreflect => (hinputs hreflect).trans hδε'⟩⟩
      · let budget := (μ (Ioo r T)).toReal
        have hbudget : 0 ≤ budget := ENNReal.toReal_nonneg
        let tolerance := ν * δ / (root * (1 + budget))
        have htolerance : 0 < tolerance := by dsimp only [tolerance]; positivity
        have hcap : root * (tolerance * budget) ≤ ν * δ := by
          refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left zero_le_one) htolerance.le) hroot.le).trans_eq ?_
          dsimp only [tolerance]
          field_simp [hroot.ne', (by positivity : 0 < 1 + budget).ne']
        obtain ⟨K, hK, A₀, hA₀, herror⟩ := e.exists_floorInputHullMask_localization_error basePoint hν htolerance
        refine ⟨K, hK, A₀, hA₀, fun A hA => ?_⟩
        obtain ⟨hb', hb₁', hbalance, hwhole, hmarked⟩ := herror A hA
        refine ⟨hb', hb₁', hbalance, ?_⟩
        intro a q ha haq hqe
        let auxiliary := e.floorInputHullMask basePoint K A
        let marks := floorTaylorQueueMarks e.taylorActive
        let raw := e.transition.floorLowLowWork hu M a q
        let marked := e.transition.floorLowLowBandMarkedWork hu M e.chartRegistry.packets marks a q
        let selected := e.transition.floorLowLowLocalizedWork hu M auxiliary hb' hb₁' a q
        let localized := e.transition.floorLowLowLocalizedMarkedWork hu M e.chartRegistry.packets marks
          (periodicFloorPatchedMask M e.transition.mask auxiliary)
          (periodicFloorPatchedMask_measurable M e.transition.maskMeasurable hb')
          (periodicFloorPatchedMask_abs_le_one M e.transition.maskBound hb₁') a q
        let localizedOldMask := e.transition.floorLowLowLocalizedMarkedWork hu M e.chartRegistry.packets marks auxiliary hb' hb₁' a q
        have hqT := hqe.trans_lt hregular
        have hpay : (μ (Ioc a q)).toReal ≤ budget :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans_lt hqT⟩))
        have hspend (x : ℝ) (hx : ν * |x| ≤ tolerance * (μ (Ioc a q)).toReal) : root * |x| ≤ δ := by
          apply le_of_mul_le_mul_left _ hν
          rw [mul_left_comm]
          exact (mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left hpay htolerance.le)) hroot.le).trans hcap
        have hlocal : root * |marked - localized| ≤ δ := hspend _ (hmarked (hr.1.trans ha) haq hqT)
        have hselected : root * |raw - selected| ≤ δ := hspend _ (hwhole (hr.1.trans ha) haq hqT)
        obtain ⟨hmarkSmall, hrawSmall, hnear, hshift⟩ := hsmall ha haq hqe
        change root * |marked| ≤ δ at hmarkSmall
        change root * |raw| ≤ δ at hrawSmall
        have hlocalMark : root * |localized| ≤ 2 * δ := by
          have h := hfull (work := localized) (marked := marked) hroot.le
          rw [abs_sub_comm localized marked] at h
          linarith only [h, hlocal, hmarkSmall]
        have hselectedSmall : root * |selected| ≤ 2 * δ := by
          have h := hfull (work := selected) (marked := raw) hroot.le
          rw [abs_sub_comm selected raw] at h
          linarith only [h, hselected, hrawSmall]
        have hpatchEq : localized = localizedOldMask :=
          (e.transition.floorLowLowLocalizedMarkedWork_eq_patched hu hK auxiliary hb' hb₁'
            (e.floorInputHullMask_supported basePoint K A) e.chartRegistry.packets marks).symm
        have hleftover : root * |selected - localizedOldMask| ≤ 4 * δ := by
          rw [← hpatchEq]
          have habs : |selected - localized| ≤ |selected| + |localized| := by simpa using abs_sub_le selected 0 localized
          have h := mul_le_mul_of_nonneg_left habs hroot.le
          rw [mul_add] at h
          linarith only [h, hselectedSmall, hlocalMark]
        have hnear := hnear auxiliary hb' hb₁'
        have hphysical := (hshift hK auxiliary hb' hb₁' (e.floorInputHullMask_supported basePoint K A)).2
          (e.floorInputHullMask_reflect basePoint K A)
        change root * |e.transition.floorPatchedNearReceiverWork u M auxiliary hb' hb₁' a q| ≤ δ at hnear
        change root * e.transition.sumAbsFloorPatchedInputWork u M auxiliary hb' hb₁' a q ≤ δ at hphysical
        have htotal := hbalance.scale_mul_sumAbs_le hroot.le (hr.1.trans ha) haq hqT
        change root * e.transition.sumAbsFloorPatchedBalance hu M auxiliary hb' hb₁' e.chartRegistry.packets marks a q ≤
          2 * (root * |localized| + root * |selected - localizedOldMask| +
            root * e.transition.sumAbsFloorPatchedInputWork u M auxiliary hb' hb₁' a q +
            root * |e.transition.floorPatchedNearReceiverWork u M auxiliary hb' hb₁' a q|) at htotal
        exact htotal.trans (by linarith only [hlocalMark, hleftover, hnear, hphysical, hδε, hε])
      · have hKM (k : ℤ) (hk : k ∈ e.shells) : M ≤ periodicDyadicScale k :=
          max_le (periodicDyadicScale_pos k).le ((e.shell_range k).mp hk).2.1
        by_cases hhigh : charge / 16 / root < |e.transition.highInputWork hu M r e.time|
        · exact Or.inr (e.aboveFloorRegistry.first_crossing e.transition ⟨e.time_mem.1, e.time_mem.2.le⟩ hhigh)
        left
        have hbudgetHigh : root * e.transition.highInputWork hu M r e.time ≤ charge / 16 := by
          calc
            _ ≤ root * (charge / 16 / root) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_of_not_gt hhigh)) hroot.le
            _ = _ := by rw [mul_comm, div_mul_cancel₀ _ hroot.ne']
        have hsplit := hu.retainedTransitionWork_eq_high_add_floor_terms hr.1 e.time_mem.1.le hregular hKM e.transition
        have hlow : root * (if e.transition.second then 0 else e.transition.floorLowLowWork hu M r e.time) ≤ charge / 16 := by
          cases hsecond : e.transition.second
          · simp only [Bool.false_eq_true, if_false]
            have h := (mul_le_mul_of_nonneg_left (le_abs_self _) hroot.le).trans
              (hsmall le_rfl e.time_mem.1.le le_rfl).2.1
            exact h.trans hδcharge
          · simpa only [hsecond, if_true, mul_zero] using (div_nonneg hcharge.le (by norm_num : (0 : ℝ) ≤ 16))
        have hchargeWork := mul_le_mul_of_nonneg_right e.transition_charge hroot.le
        change charge / 4 / root * root ≤ e.transition.runningWork u r e.time * root at hchargeWork
        rw [div_mul_cancel₀ _ hroot.ne', mul_comm (e.transition.runningWork u r e.time), hsplit, mul_add, mul_add] at hchargeWork
        have htransport : charge / 8 ≤ root * e.transition.floorTransportResidualWork M u r e.time := by
          linarith only [hchargeWork, hlow, hbudgetHigh]
        refine ⟨htransport, ?_⟩
        have hstrict : charge / 16 / root < |e.transition.floorTransportResidualWork M u r e.time| := by
          apply (div_lt_iff₀ hroot).mpr
          rw [mul_comm]
          exact (show charge / 16 < charge / 8 by linarith only [hcharge]).trans_le
            (htransport.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hroot.le))
        let registry := e.transportRegistry
        have htransportHit := registry.first_crossing e.transition hKM ⟨e.time_mem.1, e.time_mem.2.le⟩ hstrict
        exact ⟨registry.bound, registry.bound_pos, registry.gap, registry.gap_pos, registry.frontier, registry.frontier_pos,
          registry.packets, registry.records, registry.records_card, registry.records_first, htransportHit,
          htransportHit.admission (le_max_left 0 _) hr.1 e.time_mem.2.le (w (terminal n)).paid.rightLtTerminal
            registry.gap_pos registry.frontier_pos e.shell_range (fun x hx => (registry.records_first x hx).2.2.1) registry.record_of⟩
    · obtain ⟨t, ht, henergy, hfirst, hfresh, hheat, hpay | hrecord⟩ := hhit
      · let a := ownershipHeatWindowStart ν 1 (Real.sqrt M * η) (Real.sqrt M * η) M r t
        have hsub : Ioc a t ⊆ Ioo r T := fun q hq =>
          ⟨hb.1.trans_lt (hfresh.trans hq.1), hq.2.trans_lt
            (ht.2.trans (e.time_mem.2.trans (w (terminal n)).paid.rightLtTerminal))⟩
        have hspent := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
        exact False.elim ((htail.trans_le (min_le_left _ _)).not_ge (hpay.trans hspent))
      · exact Or.inr ⟨t, ht, henergy, hfirst, hfresh, hheat, hrecord⟩
  · have htailPayment := htail.trans_le (min_le_left _ _)
    refine ⟨payment, hpayment, htailPayment, htail.trans_le (min_le_right _ _), ?_⟩
    intro b hb
    have hresetRegular : max b r ∈ Ico 0 T :=
      ⟨hr.1.trans (le_max_right b r), max_lt hb hr.2⟩
    obtain ⟨Λ, _, hlate⟩ := hu.exists_scale_highBandExit_after_prefix hν hr hb hB hcharge htest
    obtain ⟨Λabove, _, haboveLate⟩ := hu.exists_scale_bandGradient_after_prefix_with_loss (B := B)
      (charge := charge / 4) (ρ := (1 / 16 : ℝ) / 16) hν hr hresetRegular.2
      (div_pos hcharge (by norm_num)) haboveTest (by norm_num) 7
    obtain ⟨Λtransport, _, htransportLate⟩ := hu.exists_scale_floorTransportGradient_after_prefix_with_loss
      (B := B) (ρ := (1 / 16 : ℝ) / 16) hν hr hresetRegular.2 hcharge (by norm_num) 7
    have hmean₀ : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
    let radiusFactor := 256 * max 1 B
    let heatScale := 4 * radiusFactor ^ 2 / (1 / 16 : ℝ) ^ 2
    let inputScale := 256 * 360 * (max 1 radiusFactor) ^ 3 * (T - max b r) * (1 + payment / ν)
    have hbEventually : ∀ᶠ n in atTop, max b r < (w (terminal n)).paid.right :=
      (tendsto_order.mp hterminal).1 (max b r) hresetRegular.2
    filter_upwards [tendsto_atTop.mp hLower Λ, tendsto_atTop.mp hLower Λabove, tendsto_atTop.mp hLower Λtransport,
      tendsto_atTop.mp hLower heatScale, tendsto_atTop.mp hLower inputScale, hbEventually]
      with n hn haboven htransportn hheatn hinputn hbS
    let e := exits n
    let rootScale := lower (pick n)
    let M := max 0 (floor (pick n))
    have hs := (w (terminal n)).paid.rightLtTerminal
    have hrs := e.time_mem.1.trans e.time_mem.2
    have hfloorLower : (1 / 16 : ℝ) * Real.sqrt rootScale ≤ M / 4 := by
      have hpow := sqrt_le_recurrent_floor_power e.scale_ge_one
      calc
        _ = Real.sqrt rootScale / 16 := by ring
        _ ≤ rootScale ^ (5 / 9 : ℝ) / 16 := div_le_div_of_nonneg_right hpow (by norm_num)
        _ = floor (pick n) / 4 := by dsimp only [floor, rootScale]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
    have haboveFrontier : e.aboveFloorRegistry.frontier = recurrentInputRegistryFrontier u r (w (terminal n)).paid.right
        ((charge / 4) / 4 / rootScale) (aboveTestConstant * periodicDyadicScale ((e.cutoff + 3 : ℕ) : ℤ) ^ 5) / 2 := by
      rw [← e.above_floor_bound, show charge / 4 / 4 / rootScale = charge / 16 / rootScale by ring]
      exact e.aboveFloorRegistry.frontier_eq
    let gradient (D : Finset WaveVector) (t : ℝ) :=
      ∑ k ∈ D, frequencyMagnitude k ^ 2 * velocityModeEnergy (fun x => u (x, t)) k
    let abovePrefix (D : Finset WaveVector) :=
      ∀ k ∈ D, (1 / 16 : ℝ) / 16 * Real.sqrt rootScale ≤ frequencyMagnitude k
    have hAboveAfter {t : ℝ} (hrt : r ≤ t) (D : Finset WaveVector) (hmin : abovePrefix D)
        (hgrad : (e.aboveFloorRegistry.frontier / 2) / rootScale ^ 7 ≤ gradient D t) : max b r < t :=
      haboveLate hrs hs haboven hrt e.cutoff e.cutoff_bound haboveFrontier D hmin hgrad
    have hTransportAfter {t : ℝ} (hrt : r ≤ t) (D : Finset WaveVector) (hmin : abovePrefix D)
        (hgrad : (e.transportRegistry.frontier / 2) / rootScale ^ 7 ≤ gradient D t) : max b r < t :=
      htransportLate hrs hs htransportn hrt e.cutoff e.cutoff_bound e.transportRegistry D hmin hgrad
    have hminimum (D : Finset WaveVector) (hmin : ∀ k ∈ D, M / 4 ≤ frequencyMagnitude k) : abovePrefix D := by
      intro k hk
      exact (mul_le_mul_of_nonneg_right (by norm_num : (1 / 16 : ℝ) / 16 ≤ 1 / 16)
        (Real.sqrt_nonneg _)).trans (hfloorLower.trans (hmin k hk))
    have hpowSeven : 1 ≤ rootScale ^ 7 := one_le_pow₀ e.scale_ge_one
    let stages (frontier : ℝ) (hfrontier : 0 < frontier) (R : ℝ) (hR : R ∈ e.transportRadii) :
        TransportHeatInputRegistry hu (max b r) (w (terminal n)).paid.right R
          (Real.sqrt (frontier / 2) / R) payment := by
      have hR₀ : 0 < R := by
        rcases Finset.mem_insert.mp hR with hlow | hhigh
        · rw [hlow]
          have hroot₀ : 0 < rootScale := zero_lt_one.trans_le e.scale_ge_one
          dsimp only [floor]
          positivity
        · rw [Finset.mem_singleton.mp hhigh]
          have := periodicDyadicScale_pos ((e.cutoff + 3 : ℕ) : ℤ)
          positivity
      exact Classical.choice (hu.exists_transportHeatInputRegistry hν hresetRegular.1 hbS hs
        (div_pos (Real.sqrt_pos.mpr (half_pos hfrontier)) hR₀) hpayment)
    have hParent {labels : Finset OwnershipInputPacketIndex} {frontier q : ℝ} (hfrontier : 0 < frontier)
        (hAfter : ∀ {t : ℝ}, r ≤ t → ∀ D : Finset WaveVector, abovePrefix D →
          (frontier / 2) / rootScale ^ 7 ≤ gradient D t → max b r < t)
        (hqe : q ≤ e.time)
        (houtside : OneSidedInputVelocityTest labels u r q frontier (floor (pick n)) (B * rootScale)
          (4 * periodicDyadicScale ((e.cutoff + 3 : ℕ) : ℤ)) (M / 4)) :
        b < q ∧ e.HasStagedBandParent labels frontier b payment q (stages frontier hfrontier) := by
        obtain ⟨P, hP, hne, t, ht, R, hR, hside, hmin, hgrad, v, hsupport, hsol, hunit, hhitV, hfirstV⟩ := houtside
        let D := ownershipInputClusterModes P
        have hRmem : R ∈ e.transportRadii := hside.elim
          (fun h => Finset.mem_insert.mpr (Or.inl h.1))
          (fun h => Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.1)))
        let stage := stages frontier hfrontier R hRmem
        have hafter := hAfter ht.1 D (hminimum D hmin)
          ((div_le_self (half_pos hfrontier).le hpowSeven).trans hgrad)
        have htq := ht.2
        have hroot₀ : 0 < rootScale := zero_lt_one.trans_le e.scale_ge_one
        have hsqrt : Real.sqrt rootScale ≤ rootScale := by
          rw [Real.sqrt_le_left hroot₀.le]
          nlinarith only [mul_nonneg hroot₀.le (sub_nonneg.mpr e.scale_ge_one)]
        have hrootSq : rootScale ≤ rootScale ^ 2 := by
          nlinarith only [mul_nonneg hroot₀.le (sub_nonneg.mpr e.scale_ge_one)]
        have hRbound : R ≤ radiusFactor * rootScale ^ 2 := by
          rcases hside with ⟨hRlow, _⟩ | ⟨hRhigh, _⟩
          · have hpow : rootScale ^ (5 / 9 : ℝ) ≤ rootScale := by
              simpa only [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le e.scale_ge_one (by norm_num : (5 / 9 : ℝ) ≤ 1)
            have hcoeff : 2 ≤ radiusFactor :=
              (by norm_num : (2 : ℝ) ≤ 256 * 1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
            calc
              _ = 2 * rootScale ^ (5 / 9 : ℝ) := by rw [hRlow]; dsimp only [floor, rootScale]; ring
              _ ≤ 2 * rootScale ^ 2 := mul_le_mul_of_nonneg_left (hpow.trans hrootSq) (by norm_num)
              _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
          · have hcut := mul_le_mul_of_nonneg_left e.cutoff_bound (show 0 ≤ (4 : ℝ) by norm_num)
            rw [hRhigh]
            calc
              _ ≤ 4 * (64 * max 1 B * (rootScale * Real.sqrt rootScale)) := hcut
              _ ≤ 4 * (64 * max 1 B * (rootScale * rootScale)) := by gcongr
              _ = _ := by dsimp only [radiusFactor]; ring
        have hRhi (k : WaveVector) (hk : k ∈ D) : frequencyMagnitude k ≤ R :=
          hside.elim (fun h => (h.2 k hk).le) (fun h => (h.2 k hk).2)
        have hts := htq.trans_le (hqe.trans e.time_mem.2.le)
        have htT := hts.trans hs
        let ρ := (1 / 16 : ℝ)
        have hα : 0 < ρ * Real.sqrt rootScale := by positivity
        let A := Real.sqrt (frontier / 2) / R
        have hA : 0 < A := div_pos (Real.sqrt_pos.mpr (half_pos hfrontier)) hR
        have hlow (k : WaveVector) (hk : k ∈ D) : ρ * Real.sqrt rootScale ≤ frequencyMagnitude k :=
          hfloorLower.trans (hmin k hk)
        have hsmallGradient (D' : Finset WaveVector) (hD' : abovePrefix D') :
            gradient D' (max b r) < (frontier / 2) / rootScale ^ 7 :=
          lt_of_not_ge fun h => (lt_irrefl _) (hAfter (le_max_right _ _) D' hD' h)
        have hpow : rootScale ^ 4 ≤ rootScale ^ 7 := calc
          _ ≤ rootScale ^ 4 * rootScale ^ 3 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ e.scale_ge_one)
          _ = _ := by ring
        have hsmallHeat : gradient D (max b r) ≤ (frontier / 2) / rootScale ^ 4 :=
          (hsmallGradient D (hminimum D hmin)).le.trans
            (div_le_div_of_nonneg_left (half_pos hfrontier).le (by positivity) hpow)
        have hrad : 4 * R ^ 2 ≤ (ρ * Real.sqrt rootScale) ^ 2 * rootScale ^ 4 := calc
          _ ≤ 4 * (radiusFactor * rootScale ^ 2) ^ 2 := by gcongr
          _ = (4 * radiusFactor ^ 2) * rootScale ^ 4 := by ring
          _ ≤ (rootScale * ρ ^ 2) * rootScale ^ 4 := mul_le_mul_of_nonneg_right
            ((div_le_iff₀ (by norm_num : 0 < ρ ^ 2)).mp hheatn) (by positivity)
          _ = _ := by rw [mul_pow ρ (Real.sqrt rootScale) 2, Real.sq_sqrt hroot₀.le, mul_comm rootScale (ρ ^ 2)]
        have hheatBundle := hu.hasTransportHeatPackets_of_bandGradient_reset hν hmean₀ hresetRegular.1 hafter htT
          hfrontier hα hR hrad D hlow hRhi v (fun k _ => hsol k) hunit hsmallHeat hhitV
        refine ⟨(le_max_left b r).trans_lt (hafter.trans htq), P, hP, hne, t, ⟨hafter, ht.2⟩, R, hR, hRmem, hside,
          hmin, hgrad, v, hsupport, hsol, hunit, hhitV, hfirstV, hheatBundle, ?_⟩
        have hrecord : hu.HasTransportHighInputRecord D ((1 / 16 : ℝ) * Real.sqrt rootScale) R A (max b r) t payment
            (stage.packets : Set OwnershipSpatialSourceIndex) := by
          rcases hheatBundle.payment_or_highInputRecord_in_registry
            hν hmean₀ hα hA (hr.1.trans (le_max_right b r)) htT hpayment
            (fun k hk => ⟨hlow k hk, hRhi k hk⟩) (fun k _ => hsol k) hunit
            (fun hba hat => stage.extracts hba hat hts.le) with hpaid | hrecord
          · obtain ⟨hstart, _⟩ := hheatBundle
            have hsub : Ioc (ownershipHeatWindowStart ν ((1 / 16 : ℝ) * Real.sqrt rootScale)
                  A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 (max b r) t) t ⊆
                Ioo r T := fun _ hx => ⟨((le_max_right b r).trans hstart).trans_lt hx.1, hx.2.trans_lt htT⟩
            exact (hpaid.not_gt ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htailPayment)).elim
          · exact hrecord
        obtain ⟨S, hS, hSn, z, hz, hzhit, hzfirst, hparentBand, hparent⟩ :=
          hu.transportVelocityParent_with_crossing_of_reset_gradient (ρ := ρ) (upperFactor := radiusFactor) hν
            hresetRegular htT hpayment e.scale_ge_one hinputn hfrontier hR hRbound hsmallGradient D stage.packets hrecord
        have hmem := stage.mem_records_of_first_crossing S hS ⟨hz.1, hz.2.le.trans hts.le⟩ hzhit hzfirst
        exact ⟨hrecord, S, hSn, z, hz, hmem, hparentBand, hparent⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t hrt D hD hgrad
      exact hlate hrs hs hn hrt e.cutoff e.cutoff_bound e.frontier_eq D hD hgrad
    · let registry := e.aboveFloorRegistry
      refine ⟨stages registry.frontier registry.frontier_pos, ?_⟩
      rcases e.above_floor_route with hwithin | ⟨q, hq, hchargeHit, hfirst, hdetector⟩
      · exact Or.inl hwithin
      obtain ⟨hbq, hparent⟩ := hParent registry.frontier_pos hAboveAfter hq.2.le hdetector
      exact Or.inr ⟨q, ⟨hbq, hq.2⟩, hchargeHit, hfirst, hparent⟩
    · let registry := e.transportRegistry
      let transportStages := stages registry.frontier registry.frontier_pos
      have hAdmission (x : FloorTaylorEvent) (hx : x ∈ registry.admittedEvents e.shells e.sectionModes M) :
          max b r < x.2 := by
        obtain ⟨ht, hpower, hmin⟩ := registry.admittedEvent_time_and_power hrs.le (le_max_left 0 _) hx
        have hxreg : x.2 ∈ Ico 0 T := ⟨hr.1.trans ht.1, ht.2.trans_lt hs⟩
        have hgrad := hpower.trans (hu.ownershipInputClusterPower_le_bandGradient hxreg x.1)
        exact hTransportAfter ht.1 (ownershipInputClusterModes x.1) (hminimum _ hmin)
          ((div_le_self (half_pos registry.frontier_pos).le hpowSeven).trans
            ((half_le_self registry.frontier_pos.le).trans hgrad))
      have hTransportParent (q : ℝ) (hqe : q ≤ e.time)
          (houtside : OneSidedInputVelocityTest (ownershipRegistryInputLabels registry.packets) u r
            (q - registry.gap / 2) registry.frontier (floor (pick n)) (B * rootScale)
            (4 * periodicDyadicScale ((e.cutoff + 3 : ℕ) : ℤ)) (M / 4)) :
          b < q ∧ e.HasStagedTransportParent b payment q transportStages := by
        have hgap := sub_lt_self q (half_pos registry.gap_pos)
        obtain ⟨hbq, hparent⟩ := hParent registry.frontier_pos hTransportAfter (hgap.le.trans hqe) houtside
        exact ⟨hbq.trans hgap, hparent⟩
      refine ⟨transportStages, hAdmission, ?_, ?_⟩
      · rcases e.transport_route with hwithin | ⟨q, hq, hhit, hfirst, hcovered | houtside⟩
        · exact Or.inl hwithin
        · obtain ⟨x, hx, hne, hmarks, hwhen, _⟩ := hcovered
          have hafter := hAdmission x hx
          have hxgap : x.2 ∈ Ioc r (q - registry.gap) :=
            hwhen.resolve_left (ne_of_gt ((le_max_right b r).trans_lt hafter))
          have hbq := (le_max_left b r).trans_lt (hafter.trans (hxgap.2.trans_lt (sub_lt_self q registry.gap_pos)))
          exact Or.inr ⟨q, ⟨hbq, hq.2⟩, hhit, hfirst, Or.inl ⟨x, hx, hne, hmarks, hafter, hxgap.2⟩⟩
        · obtain ⟨hbq, hparent⟩ := hTransportParent q hq.2.le houtside
          exact Or.inr ⟨q, ⟨hbq, hq.2⟩, hhit, hfirst, Or.inr hparent⟩
      · rcases e.transport_unmarked_route with hwithin | ⟨q, hq, hhit, hfirst, houtside⟩
        · exact Or.inl hwithin
        · obtain ⟨hbq, hparent⟩ := hTransportParent q hq.2.le houtside
          exact Or.inr ⟨q, ⟨hbq, hq.2⟩, hhit, hfirst, hparent⟩

/-- Chronological recurrent blocks with exactly the marked visit outputs
    as the initial seeds of each block. -/
theorem SolvesOn.exists_diagonal_recurrent_bandExits_after
    {T ν R ledgerEnd : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} {basePoint : Space}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) (hR : 1 < R) (hledger : ledgerEnd ∈ Ico 0 T)
    (w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u basePoint)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hleft : Tendsto (fun n => (w n).paid.left) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop)
    (m : ℕ) (hm : 0 < m) :
    hu.DiagonalRecurrentBandExitsAfter (R := R) (ledgerEnd := ledgerEnd) w roots shell (fun _ D => D) :=
  hu.exists_diagonal_recurrent_bandExits_after_with_seeds hν hu₀ hmean hR hledger w hchrono hscale hleft
    roots shell hroots hvisit m hm (fun _ D => D) (fun _ _ _ hD₀ hD => ⟨Finset.Subset.rfl, hD₀, hD⟩)

/-- Chronological recurrent blocks with one finite annulus assigned at
    each root scale before choosing the block masks. The actual visit
    outputs and the assigned annulus are the initial seeds. -/
theorem SolvesOn.exists_diagonal_recurrent_bandExits_after_with_annulus
    {T ν R ledgerEnd : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} {basePoint : Space}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) (hR : 1 < R) (hledger : ledgerEnd ∈ Ico 0 T)
    (w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u basePoint)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hleft : Tendsto (fun n => (w n).paid.left) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop)
    (m : ℕ) (hm : 0 < m) (O : ℝ → Finset WaveVector)
    (hO : ∀ a ≥ (1 : ℝ), ∀ k ∈ O a,
      a ^ (5 / 9 : ℝ) < frequencyMagnitude k ∧ frequencyMagnitude k < 768 * (R * a)) :
    hu.DiagonalRecurrentBandExitsAfter (R := R) (ledgerEnd := ledgerEnd) w roots shell (fun a D => D ∪ O a) :=
  hu.exists_diagonal_recurrent_bandExits_after_with_seeds hν hu₀ hmean hR hledger w hchrono hscale hleft
    roots shell hroots hvisit m hm (fun a D => D ∪ O a) (by
      intro a ha D hD₀ hD
      have hO₀ : (0 : WaveVector) ∉ O a := by
        intro h
        have hlo := (hO a ha 0 h).1
        simp only [frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hlo
        exact (not_lt_of_ge (by positivity : 0 ≤ a ^ (5 / 9 : ℝ))) hlo
      refine ⟨Finset.subset_union_left, fun h => (Finset.mem_union.mp h).elim hD₀ hO₀, ?_⟩
      intro k hk
      rcases Finset.mem_union.mp hk with hk | hk
      · exact hD k hk
      · simpa only [show 4 * (a ^ (5 / 9 : ℝ) / 4) = a ^ (5 / 9 : ℝ) by ring] using hO a ha k hk)

#print axioms SolvesOn.exists_diagonal_recurrent_bandExits_after
#print axioms SolvesOn.exists_diagonal_recurrent_bandExits_after_with_annulus

end NavierStokes
