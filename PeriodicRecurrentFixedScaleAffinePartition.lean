import PeriodicRecurrentFixedScaleAffineSaturation
import PeriodicRecurrentAffinePrefixRegistry
import PeriodicFlexibleReceiverFloorDecay

open MeasureTheory Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

private noncomputable def affineWindowEvents {count : ℕ} (localEvents : Fin count → Register) : Register := by
  classical
  exact Finset.univ.biUnion localEvents

set_option maxHeartbeats 6500000 in
/-- Fix a short affine partition and its parent universes on the entire
    recurrent block before the signed crossing. Every above-threshold
    pairing ending by the final crossing has an earlier active parent
    or a frequency below the heat input floor. At that crossing the
    physical two-low work differs from its marked part by a bounded debit. -/
theorem exists_fixedScale_affineRawWork_partition_saturation :
    ∃ C > (0 : ℝ), ∀ {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment
      terminal E₀ window floorTolerance : ℝ}
      {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint),
    0 < ν → SmoothPeriodicSolenoidal u₀ → spatialMean u₀ = 0 →
    0 ≤ r → s < T → 0 < terminal → 1 < E₀ →
    0 < window → 0 < floorTolerance →
    ∀ (threshold : ℕ → ℕ → ℝ), (∀ count j, 0 < threshold count j) →
    1 ≤ max 0 floor → max 0 floor ≤ scale ^ (5 / 9 : ℝ) →
    terminal ≤ scale * (∑ n ∈ seeds, velocityModeEnergy (fun y => u (y, s)) n) →
    scale * highVelocityEnergy (fun y => u (y, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8 →
    ∀ m : ℕ, 0 < m →
    (dissipationMeasure T ν 0 u (Ioo r T)).toReal < affineFramePayment ν E₀ window →
    e.taylorChart = FloorTaylorChart.of_smooth_center
      (inv_pos.mpr (zero_lt_one.trans_le e.scale_ge_one)) e.taylorChart.center e.taylorChart.centerContinuous →
    let root : ℝˣ := Units.mk0 scale (zero_lt_one.trans_le e.scale_ge_one).ne'
    let M := max 0 floor
    let chart := e.taylorChart
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    ∃ count > (0 : ℕ), ∃ time : ℕ → ℝ, time 0 = r ∧ time count = s ∧
      (∀ t ∈ Icc r s, ∃ j < count, t ∈ Icc (time j) (time (j + 1))) ∧
      (∀ j < count, r ≤ time j ∧ time j < time (j + 1) ∧ time (j + 1) ≤ s ∧
        scale ^ 2 * (time (j + 1) - time j) ≤ window) ∧
      let center (j : Fin count) := chart.center ∘ physicalTime root (time j)
      let frame (j : Fin count) (t : ℝ) :=
        (e.taylorFrame (time j)).symm.trans (e.taylorFrame (physicalTime root (time j) t))
      ∃ localEvents : Fin count → Register, (∀ j, (localEvents j).card ≤ 1) ∧
      let events := affineWindowEvents localEvents
      let expanded := ret.addSourceEvents events
      ∃ L : ℝ, ∃ hL : expanded.width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ), ∃ N : ℕ,
      N₀ ≤ N ∧ expanded.taylorCutoff ≤ N ∧
      ∃ queue : FlexibleFloorWorkRegistries hu r s M scale⁻¹ floorTolerance N,
      ∃ split : FlexibleFloorWorkSplitRegistry queue,
        let wide := (expanded.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
        (∀ k ∈ wide.shells, periodicDyadicBandModes k ⊆ retainedRegistryInputModes N (wide.receiverSignedSection N)) ∧
        ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        let cells := periodicTransitionLabels L N₀
        let test (active : Register) (i : CellLabel) :=
          wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) i
        let Ψ (j : Fin count) (active : Register) (i : CellLabel) :=
          affinePullbackMovingTest root (time j) (center j) (frame j) ((test active i).movingTaylorReceiverAt chart M c)
        let run (active : Register) :=
          (wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)).run
            (wide.zero_notMem_receiverSignedSection N) u r L
        ∀ initial ⊆ expanded.events,
          ∃ final : Register, initial ⊆ final ∧ final ⊆ wide.events ∪ split.expandedEvents ∧
            (∀ i, terminal / 4 ≤ scale * (test final i).maskEnergy u s) ∧
            ∃ i ∈ cells, ∃ q ∈ Ioo r s, |run final i q| = σ ∧
              (∀ j ∈ cells, ∀ t ∈ Ico r q, |run final j t| < σ) ∧
              (∀ t ∈ Icc r q, ∀ j, (test final j).maskEnergy u t ≤ (3 * terminal / 16) / scale) ∧
              (∀ j ∈ periodicTransitionLabels L N, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
                |queue.work chart (test final j) final part t| ≤ floorTolerance) ∧
              (∀ x ∈ final, x ∈ queue.contactEvents → x.2 ∈ Ico r q →
                split.SideResolved (heatInputFloor scale) final x q) ∧
              (∀ j ∈ periodicTransitionLabels L N,
                ν * |(test final j).floorLowLowWork hu M r q -
                  (test final j).floorLowLowMarkedWork hu M queue.chart.packets (floorTaylorQueueMarks final) r q| ≤
                  3 * ν * floorTolerance +
                    C * Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ)) * (dissipationMeasure T ν 0 u (Ioc r q)).toReal) ∧
              ∀ (j : Fin count) (i : CellLabel) (t : ℝ), i ∈ cells →
                time (j : ℕ) ≤ t → t ≤ time ((j : ℕ) + 1) → t ≤ q →
                threshold count j < |∫ z in (0 : ℝ)..normalizedTime root (time j) t,
                  parabolicAffineMovingLowSourceTrace root (time j) M u (center j) (frame j) (Ψ j final i) z| →
                ∃ x ∈ localEvents j, x.2 ∈ Ico r q ∧ AffineGlobalParent hu (time j) t x ∧
                  (x ∈ final ∨ ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale) := by
  classical
  obtain ⟨C, hC, hdebit⟩ := exists_flexibleReceiver_floorLowLow_debit_bound
  refine ⟨C, hC, ?_⟩
  intro T ν r s scale B floor charge detector testConstant aboveTestConstant b payment terminal E₀ window floorTolerance
    u₀ u p hu seeds e regs basePoint ret hν hu₀ hmean hr hs hterminal hE₀ hwindow hfloorTolerance
    threshold hthreshold hM hMscale hseed hreset m hm htail hchart root M chart c
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hmean₀ : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
  have hrs := e.time_mem.1.trans e.time_mem.2
  obtain ⟨count, hcount, time, hfirst, hlast, hcover, hwindowAt⟩ :=
    exists_shortAffine_interval_partition (scale := scale) hrs hwindow
  let clock (j : Fin count) := physicalTime root (time j)
  let duration (j : Fin count) := scale ^ 2 * (time ((j : ℕ) + 1) - time j)
  let center (j : Fin count) := chart.center ∘ clock j
  let frame (j : Fin count) (t : ℝ) := (e.taylorFrame (time j)).symm.trans (e.taylorFrame (clock j t))
  let raw (j : Fin count) {N : ℕ} {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ}
      (test : PeriodicRetainedTransitionTest K N E L) :=
    affinePullbackMovingTest root (time j) (center j) (frame j) (test.movingTaylorReceiverAt chart M c)
  have hMpow : M ^ 3 ≤ scale ^ 2 := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hM) hMscale 3).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hscale.le, ← Real.rpow_natCast scale 2]
    exact Real.rpow_le_rpow_of_exponent_le e.scale_ge_one (by norm_num)
  have huniverse (j : Fin count) : ∃ events : Register, events.card ≤ 1 ∧
      ∀ {N : ℕ} {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ}
        (test : PeriodicRetainedTransitionTest K N E L), ∀ t ∈ Icc 0 (duration j),
        threshold count j <
          |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace root (time j) M u (center j) (frame j) (raw j test) z| →
        ∃ x ∈ events, AffineGlobalParent hu (time j) (clock j t) x := by
    obtain ⟨ha, had, hds, hshort⟩ := hwindowAt j j.isLt
    let a := time j
    let d := time ((j : ℕ) + 1)
    have hsub : Icc a d ⊆ Icc r s := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hds⟩
    have hel (t : ℝ) (ht : t ∈ Icc a d) :
        affineFrameEllipticity ((e.taylorFrame a).symm.trans (e.taylorFrame t)) < E₀ := by
      rcases hu.restarted_periodicLowFrequencyChart_elliptic_or_paid hν (hr.trans ha) had.le (hds.trans_lt hs)
        hM hE₀ hwindow root e.scale_ge_one hMpow hshort 0 chart.center e.taylorFrame
        (e.taylor_chart_eq.mono hsub) (fun t ht => e.taylor_frame_det t (hsub ht)) with hsafe | hpaid
      · exact hsafe t ht
      · obtain ⟨_, _, w, hleft, _, _, _, _, hpay⟩ := hpaid
        let μ := dissipationMeasure T ν 0 u
        letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
        have howned : Ioc w.left w.right ⊆ Ioo r T := fun y hy =>
          ⟨(ha.trans_eq hleft.symm).trans_lt hy.1, hy.2.trans_lt w.rightLtTerminal⟩
        have hsmall := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono howned)).trans_lt htail
        exact (hsmall.not_ge hpay).elim
    obtain ⟨hclock, _, hflow, _⟩ := hu.restarted_periodicLowFrequencyChart_on_window (hr.trans ha) had.le
      (hds.trans_lt hs) root chart.center e.taylorFrame (e.taylor_chart_eq.mono hsub)
      (fun t ht => e.taylor_frame_det t (hsub ht))
    have hframe (t : ℝ) (ht : t ∈ Icc 0 (duration j)) :
        ‖((frame j t).toContinuousLinearMap)‖ ≤ E₀ ∧ ‖(frame j t).symm.toContinuousLinearMap‖ ≤ E₀ := by
      have hh := (hel (clock j t) (hclock ht)).le
      change max ‖(frame j t).toContinuousLinearMap‖ ‖(frame j t).symm.toContinuousLinearMap‖ ≤ E₀ at hh
      exact max_le_iff.mp hh
    have hduration : 0 ≤ duration j := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr had.le)
    obtain ⟨_, _, _, _, _, events, hcard, hparent⟩ :=
      hu.exists_affineTaylorReceiver_rawParent_universe hν hmean₀ (hr.trans ha) hs
        (le_rfl : a ≤ a) hduration hM hE₀.le (hthreshold count j) root e.scale_ge_one hMscale
    refine ⟨events, hcard, ?_⟩
    intro N K E L test t ht hbad
    have hclock' : MapsTo (clock j) (Icc 0 (duration j)) (Icc r s) := fun t ht => hsub (hclock ht)
    let smooth := FloorTaylorChart.of_smooth_center (inv_pos.mpr hscale) chart.center chart.centerContinuous
    have hchart' : chart = smooth := hchart
    have hbad' : threshold count j <
        |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace root a M u (center j) (frame j)
          (affinePullbackMovingTest root a (center j) (frame j) (test.movingTaylorReceiverAt smooth M c)) z| := by
      dsimp only [raw] at hbad
      rwa [hchart'] at hbad
    obtain ⟨_, _, _, _, x, hx, _, hglobal⟩ :=
      hparent hr chart.center chart.centerContinuous (frame j) hclock' hflow hframe test t ht hbad'
    exact ⟨x, hx, hglobal⟩
  let localEvents (j : Fin count) := Classical.choose (huniverse j)
  have hchosen (j : Fin count) := Classical.choose_spec (huniverse j)
  let events := affineWindowEvents localEvents
  let expanded := ret.addSourceEvents events
  obtain ⟨L, hL, N₀, σ, hσ, hstage⟩ :=
    expanded.exists_receiverTerminal_paddedCrossing_stage hν hu₀ hmean hr hs hterminal hseed hreset m hm
  obtain ⟨N, hN₀, hNold, hMN⟩ := expanded.exists_receiver_cutoff N₀ M
  have hfloor : 0 < heatInputFloor scale := by unfold heatInputFloor; positivity
  obtain ⟨queue⟩ := exists_flexibleFloorWorkRegistries hu hν.le hr hrs hs (zero_le_one.trans hM)
    (inv_nonneg.mpr hscale.le) hfloorTolerance N
  obtain ⟨split⟩ := queue.exists_splitRegistry hr hs
  let wide := (expanded.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
  have hKD : ∀ k ∈ wide.shells,
      periodicDyadicBandModes k ⊆ retainedRegistryInputModes N (wide.receiverSignedSection N) :=
    (split.expandedHull expanded hNold hMN).2.2.1
  obtain ⟨A, hA, S, hS, hcross⟩ := hstage N hN₀ split.expandedEvents
  let cells := periodicTransitionLabels L N₀
  let test (active : Register) (i : CellLabel) :=
    wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) i
  let Ψ (j : Fin count) (active : Register) (i : CellLabel) := raw j (test active i)
  let run (active : Register) :=
    (wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)).run
      (wide.zero_notMem_receiverSignedSection N) u r L
  let hit (active : Register) (i : CellLabel) (q : ℝ) :=
    |run active i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run active j t| < σ) ∧
      (∀ t ∈ Icc r q, ∀ j, (test active j).maskEnergy u t ≤ (3 * terminal / 16) / scale)
  have hfind (active : Register) (hactive : active ⊆ wide.events ∪ split.expandedEvents) :
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q := (hcross active hactive).2
  have hclass (j : Fin count) (x : FloorTaylorEvent) (hx : x ∈ localEvents j) :
      x ∈ wide.events ∨ ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale := by
    have hxTotal : x ∈ events := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩
    rcases ret.addSourceEvents_admitted_or_below events hxTotal with hadmit | hbelow
    · have hx' : x ∈ expanded.events := Finset.mem_union_right _ hadmit
      exact Or.inl (expanded.events_subset_addSourceEvents split.expandedEvents hx')
    · exact Or.inr hbelow
  let good (active : Register) (q : ℝ) := ∀ j : Fin count,
    DynamicAffineParentCoverage hu (origin := time j) (M := M) (duration := duration j)
      (floor := heatInputFloor scale) (q := q) root (center j) (frame j) cells (Ψ j)
        (fun _ => threshold count j) (localEvents j) active
  have hresolve (active : Register) (_ : active ⊆ wide.events ∪ split.expandedEvents) (q : ℝ) (_ : q ∈ Ioo r s) :
      good active q ∨ ∃ x ∈ wide.events, x ∉ active ∧ x.2 ∈ Ico r q := by
    by_cases hdone : good active q
    · exact Or.inl hdone
    · obtain ⟨j, hj⟩ := not_forall.mp hdone
      rcases dynamicAffineParentCoverage_or_fresh (q := q) (floor := heatInputFloor scale) hu
        (hwindowAt j j.isLt).1 root (center j) (frame j) cells (Ψ j) (fun _ => threshold count j)
        (localEvents j) wide.events active (hclass j) (fun i _ t ht hb => (hchosen j).2 (test active i) t ht hb)
        with hcovered | hfresh
      · exact (hj hcovered).elim
      · exact Or.inr hfresh
  refine ⟨count, hcount, time, hfirst, hlast, hcover, hwindowAt, ?_⟩
  intro center' frame'
  refine ⟨localEvents, fun j => (hchosen j).1, ?_⟩
  intro events' expanded'
  refine ⟨L, hL, N₀, σ, hσ, N, hN₀, hNold, queue, split, ?_⟩
  intro wide'
  refine ⟨hKD, A, hA, S, hS, ?_⟩
  intro cells' test' Ψ' run' initial hinit
  have hinit' : initial ⊆ wide.events ∪ split.expandedEvents :=
    (hinit.trans (expanded.events_subset_addSourceEvents split.expandedEvents)).trans Finset.subset_union_left
  obtain ⟨history, _, hvalid, _, tail, _, htail, hretained, i, hi, q, hq, hhit, hstable, hgood⟩ :=
    split.exists_dynamic_signed_saturation (ret := wide) chart A hA S hS cells hit (heatInputFloor scale)
      hr hs hfloor (zero_lt_one.trans_le hM) hfloorTolerance hfind good hresolve initial hinit'
  let before := (initial :: history).getLast (by simp)
  let final := (before :: tail).getLast (by simp)
  have hretain : initial ⊆ final :=
    (hvalid before (List.getLast_mem (by simp))).1.trans (hretained before (by simp [before]))
  have hfinal : final ⊆ wide.events ∪ split.expandedEvents := (htail final (List.getLast_mem (by simp))).2
  refine ⟨final, hretain, hfinal, (hcross final hfinal).1, i, hi, q, hq,
    hhit.1, hhit.2.1, hhit.2.2, hstable.1, hstable.2, ?_, ?_⟩
  · intro j hj
    exact hdebit wide N queue chart (test final j) final hν hr hs hterminal hM hMscale ⟨hq.1, hq.2.le⟩
      (fun part => hstable.1 j hj part q ⟨hq.1.le, le_rfl⟩) hKD
      (fun t ht => (hhit.2.2 t ht j).trans (div_le_div_of_nonneg_right (by linarith) hscale.le))
  · intro j k t hk hleft hright htq hbad
    let z := normalizedTime root (time j) t
    have hz : z ∈ Icc 0 (duration j) :=
      ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hleft), normalizedTime_monotone root (time j) hright⟩
    have hphys : clock j z = t := physicalTime_normalizedTime root.ne_zero (time j) t
    have hzq : clock j z ≤ q := by rwa [hphys]
    obtain ⟨x, hx, hparent, hstatus⟩ := hgood j k hk z hz hzq hbad
    change AffineGlobalParent hu (time j) (clock j z) x at hparent
    rw [hphys] at hparent
    have hxq : x.2 ∈ Ico r q :=
      ⟨(hwindowAt j j.isLt).1.trans hparent.2.1.1, hparent.2.1.2.trans_le htq⟩
    exact ⟨x, hx, hxq, hparent, hstatus⟩

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
