import PeriodicAffineReceiverFixedScaleUniverse
import PeriodicDynamicAffineSaturation
import PeriodicReceiverTerminalPaddedCrossing

open MeasureTheory Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 5000000 in
/-- Fix the affine parent universe at the prescribed raw threshold, add
    its admissible events, and rerun the signed crossing with the exact
    receiver after every active-hull insertion. -/
theorem exists_fixedScale_affineRawWork_signed_saturation
    {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment a d
      terminal E₀ window threshold floorTolerance : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
    {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
    (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) (hterminal : 0 < terminal) (hE₀ : 1 < E₀)
    (hwindow : 0 < window) (hthreshold : 0 < threshold) (hfloorTolerance : 0 < floorTolerance)
    (hM : 1 ≤ max 0 floor) (hMscale : max 0 floor ≤ scale ^ (5 / 9 : ℝ))
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun y => u (y, s)) n)
    (hreset : scale * highVelocityEnergy (fun y => u (y, r))
      (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < affineFramePayment ν E₀ window)
    (ha : r ≤ a) (had : a ≤ d) (hds : d ≤ s) (hshort : scale ^ 2 * (d - a) ≤ window)
    (hchart : e.taylorChart = FloorTaylorChart.of_smooth_center
      (inv_pos.mpr (zero_lt_one.trans_le e.scale_ge_one)) e.taylorChart.center e.taylorChart.centerContinuous) :
    let root : ℝˣ := Units.mk0 scale (zero_lt_one.trans_le e.scale_ge_one).ne'
    let clock := physicalTime root a
    let duration := scale ^ 2 * (d - a)
    let frame (t : ℝ) := (e.taylorFrame a).symm.trans (e.taylorFrame (clock t))
    let M := max 0 floor
    let chart := e.taylorChart
    let center := chart.center ∘ clock
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    ∃ events : Register, events.card ≤ 1 ∧
      let expanded := ret.addSourceEvents events
      ∃ L : ℝ, ∃ hL : expanded.width ≤ L, ∃ N₀ : ℕ, ∃ σ > (0 : ℝ), ∃ N : ℕ,
      N₀ ≤ N ∧ expanded.taylorCutoff ≤ N ∧
      ∃ queue : FlexibleFloorWorkRegistries hu r s M scale⁻¹ floorTolerance N,
      ∃ split : FlexibleFloorWorkSplitRegistry queue,
        let wide := (expanded.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
        ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
        let cells := periodicTransitionLabels L N₀
        let test (active : Register) (i : CellLabel) :=
          wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) i
        let Ψ (active : Register) (i : CellLabel) :=
          affinePullbackMovingTest root a center frame ((test active i).movingTaylorReceiverAt chart M c)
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
              DynamicAffineParentCoverage hu (origin := a) (M := M) (duration := duration)
                (floor := heatInputFloor scale) (q := q) root center frame cells Ψ (fun _ => threshold) events final := by
  classical
  intro root clock duration frame M chart center c
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hmean₀ : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
  have hsub : Icc a d ⊆ Icc r s := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hds⟩
  have hMpow : M ^ 3 ≤ scale ^ 2 := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hM) hMscale 3).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hscale.le, ← Real.rpow_natCast scale 2]
    exact Real.rpow_le_rpow_of_exponent_le e.scale_ge_one (by norm_num)
  have hel (t : ℝ) (ht : t ∈ Icc a d) :
      affineFrameEllipticity ((e.taylorFrame a).symm.trans (e.taylorFrame t)) < E₀ := by
    rcases hu.restarted_periodicLowFrequencyChart_elliptic_or_paid hν (hr.trans ha) had (hds.trans_lt hs)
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
  obtain ⟨hclock, _, hflow, _⟩ := hu.restarted_periodicLowFrequencyChart_on_window (hr.trans ha) had
    (hds.trans_lt hs) root chart.center e.taylorFrame (e.taylor_chart_eq.mono hsub)
    (fun t ht => e.taylor_frame_det t (hsub ht))
  have hframe (t : ℝ) (ht : t ∈ Icc 0 duration) :
      ‖(frame t).toContinuousLinearMap‖ ≤ E₀ ∧ ‖(frame t).symm.toContinuousLinearMap‖ ≤ E₀ := by
    have hh := (hel (clock t) (hclock ht)).le
    change max ‖(frame t).toContinuousLinearMap‖ ‖(frame t).symm.toContinuousLinearMap‖ ≤ E₀ at hh
    exact max_le_iff.mp hh
  have hduration : 0 ≤ duration := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr had)
  obtain ⟨modes, hmodes, Btest, hBtest, J, events, hcard, hparent⟩ :=
    hu.exists_affineTaylorReceiver_rawParent_universe hν hmean₀ (hr.trans ha) hs
      (le_rfl : a ≤ a) hduration hM hE₀.le hthreshold root e.scale_ge_one hMscale
  let expanded := ret.addSourceEvents events
  obtain ⟨L, hL, N₀, σ, hσ, hstage⟩ :=
    expanded.exists_receiverTerminal_paddedCrossing_stage hν hu₀ hmean hr hs hterminal hseed hreset m hm
  obtain ⟨N, hN₀, hNold, _⟩ := expanded.exists_receiver_cutoff N₀ M
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hfloor : 0 < heatInputFloor scale := by unfold heatInputFloor; positivity
  obtain ⟨queue⟩ := exists_flexibleFloorWorkRegistries hu hν.le hr hrs hs (zero_le_one.trans hM)
    (inv_nonneg.mpr hscale.le) hfloorTolerance N
  obtain ⟨split⟩ := queue.exists_splitRegistry hr hs
  let wide := (expanded.addSourceEvents split.expandedEvents).widenReceiverTraces L hL
  obtain ⟨A, hA, S, hS, hcross⟩ := hstage N hN₀ split.expandedEvents
  let cells := periodicTransitionLabels L N₀
  let test (active : Register) (i : CellLabel) :=
    wide.receiverCellTestAt N split.expandedEvents active A hA (S active) (hS active) i
  let Ψ (active : Register) (i : CellLabel) :=
    affinePullbackMovingTest root a center frame ((test active i).movingTaylorReceiverAt chart M c)
  let run (active : Register) :=
    (wide.receiverSignedStage split.expandedEvents active A hA N (S active) (hS active)).run
      (wide.zero_notMem_receiverSignedSection N) u r L
  let hit (active : Register) (i : CellLabel) (q : ℝ) :=
    |run active i q| = σ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run active j t| < σ) ∧
      (∀ t ∈ Icc r q, ∀ j, (test active j).maskEnergy u t ≤ (3 * terminal / 16) / scale)
  have hfind (active : Register) (hactive : active ⊆ wide.events ∪ split.expandedEvents) :
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, hit active i q := (hcross active hactive).2
  have hclass (x : FloorTaylorEvent) (hx : x ∈ events) :
      x ∈ wide.events ∨ ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale := by
    rcases ret.addSourceEvents_admitted_or_below events hx with hadmit | hbelow
    · have hx' : x ∈ expanded.events := Finset.mem_union_right _ hadmit
      exact Or.inl (expanded.events_subset_addSourceEvents split.expandedEvents hx')
    · exact Or.inr hbelow
  have hparents (active : Register) (_ : active ⊆ wide.events ∪ split.expandedEvents)
      (i : CellLabel) (_hi : i ∈ cells) (t : ℝ) (ht : t ∈ Icc 0 duration)
      (hbad : threshold < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace root a M u center frame (Ψ active i) z|) :
      ∃ x ∈ events, AffineGlobalParent hu a (clock t) x := by
    have hclock' : MapsTo clock (Icc 0 duration) (Icc r s) := fun t ht => hsub (hclock ht)
    let smooth := FloorTaylorChart.of_smooth_center (inv_pos.mpr hscale) e.taylorChart.center e.taylorChart.centerContinuous
    have hchart' : chart = smooth := hchart
    have hbad' : threshold < |∫ z in (0 : ℝ)..t,
        parabolicAffineMovingLowSourceTrace root a M u center frame
          (affinePullbackMovingTest root a center frame ((test active i).movingTaylorReceiverAt smooth M c)) z| := by
      dsimp only [Ψ] at hbad
      rwa [hchart'] at hbad
    obtain ⟨_, _, _, _, x, hx, _, hglobal⟩ :=
      hparent hr chart.center chart.centerContinuous frame hclock' hflow hframe (test active i) t ht hbad'
    exact ⟨x, hx, hglobal⟩
  refine ⟨events, hcard, L, hL, N₀, σ, hσ, N, hN₀, hNold, queue, split, A, hA, S, hS, ?_⟩
  intro cells' test' Ψ' run' initial hinit
  have hinit' : initial ⊆ wide.events ∪ split.expandedEvents :=
    (hinit.trans (expanded.events_subset_addSourceEvents split.expandedEvents)).trans Finset.subset_union_left
  obtain ⟨final, hretain, hvalid, i, hi, q, hq, hhit, hstageWork, hside, hcovered⟩ :=
    split.exists_dynamicAffine_signed_saturation (ret := wide) chart A hA S hS cells hit (heatInputFloor scale)
      hr hs hfloor (zero_lt_one.trans_le hM) hfloorTolerance hfind ha root center frame cells
      Ψ (fun _ => threshold) events hclass hparents initial hinit'
  exact ⟨final, hretain, hvalid, (hcross final hvalid).1, i, hi, q, hq,
    hhit.1, hhit.2.1, hhit.2.2, hstageWork, hside, hcovered⟩

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
