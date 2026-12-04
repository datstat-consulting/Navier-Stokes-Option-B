import PeriodicAffineTaylorReceiverRegular
import PeriodicAffineTaylorRootScaledC1
import PeriodicSmoothFloorTaylorChart
import PeriodicRecurrentRegeneratedRetest

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 2600000 in
/-- The smooth chart selected by the recurrent exit supplies a bounded
    core, support box and test norm for the normalized pullback of the
    actual first-crossing test. -/
theorem exists_smooth_primary_affineTaylorReceiver_prefix_bounds
    {T ν terminal E₀ window : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hterminal : 0 ≤ terminal)
    (hE₀ : 1 < E₀) (hwindow : 0 < window) :
    ∃ L ≥ (0 : ℝ),
      ∀ {r s scale B floor charge detector testConstant aboveTestConstant b payment q a d : ℝ}
        {seeds : Finset WaveVector}
        {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
        {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
        {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
        {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {active : Register} {i : CellLabel},
      0 ≤ r → s < T → 1 ≤ max 0 floor → max 0 floor ≤ scale ^ (5 / 9 : ℝ) →
      ret.PrefixReceiverBound S hS terminal → ret.FirstCrossing S hS active i q →
      (dissipationMeasure T ν 0 u (Ioo r T)).toReal < affineFramePayment ν E₀ window →
      r ≤ a → a ≤ d → d ≤ q → scale ^ 2 * (d - a) ≤ window →
      ∀ (scaleUnit : ℝˣ), (scaleUnit : ℝ) = scale →
      let clock := physicalTime scaleUnit a
      let duration := (scaleUnit : ℝ) ^ 2 * (d - a)
      let frame (τ : ℝ) := (e.taylorFrame a).symm.trans (e.taylorFrame (clock τ))
      let radiusPos := inv_pos.mpr (zero_lt_one.trans_le e.scale_ge_one)
      e.taylorChart = FloorTaylorChart.of_smooth_center radiusPos e.taylorChart.center e.taylorChart.centerContinuous →
      let M := max 0 floor
      let test := ret.cellTest active (S active) (hS active) i
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let chart := e.taylorChart
      let Ψ (τ : ℝ) (y : Space) := scale⁻¹ ^ 3 • affinePullbackMovingTest scaleUnit a
        (chart.center ∘ clock) frame (test.movingTaylorReceiverAt chart M c) τ y
      let box : Set Space := Icc (fun _ => -E₀) (fun _ => E₀)
      MapsTo clock (Icc 0 duration) (Icc a d) ∧
      SolvesAffineChartOn (fun τ => periodicLowFrequencyVelocity M (fun x => u (x, clock τ)))
        ((scaleUnit : ℝ)⁻¹ ^ 2) (chart.center ∘ clock) frame (Icc 0 duration) ∧
      (∀ τ ∈ Icc 0 duration, ‖(frame τ).toContinuousLinearMap‖ ≤ E₀ ∧
        ‖(frame τ).symm.toContinuousLinearMap‖ ≤ E₀) ∧
      (∀ τ ∈ Icc 0 duration, ContDiff ℝ 1 (Ψ τ)) ∧
      (∀ τ ∈ Icc 0 duration, tsupport (Ψ τ) ⊆ box) ∧
      ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) (Icc 0 duration ×ˢ univ) ∧
      ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) (Icc 0 duration ×ˢ univ) ∧
      (∀ τ ∈ Icc 0 duration, ∀ y ∈ tsupport (Ψ τ), ‖frame τ y‖ ≤ 1) ∧
      ∀ τ ∈ Icc 0 duration, (∫ y, (‖Ψ τ y‖ + ‖fderiv ℝ (Ψ τ) y‖)) ≤ L := by
  obtain ⟨Q, hQ, hcut⟩ := FloorTaylorChart.exists_smooth_center_fderiv_bound
  obtain ⟨C, hC, hcap⟩ := hu.exists_rootScaled_affineTaylorReceiver_C1 hν.le
  have hE₀₀ : 0 ≤ E₀ := zero_le_one.trans hE₀.le
  let L := (2 * E₀) ^ 3 * ‖spatialTranspose‖ * (E₀ + E₀ ^ 2 * (Q + 3)) *
    (C * Real.sqrt (cellEnergy 0 u₀) * Real.sqrt terminal)
  refine ⟨L, by dsimp only [L]; positivity, ?_⟩
  intro r s scale B floor charge detector testConstant aboveTestConstant b payment q a d seeds e regs
    basePoint ret S hS active i hr hs hM hMscale hprefix hcross htail ha had hdq hshort scaleUnit hunit clock duration frame
    radiusPos hchart M test c chart Ψ box
  have hqs : q ≤ s := by
    obtain ⟨stop, hstop, hq, _⟩ := hcross
    exact hq.2.le.trans hstop.2
  have hds : d ≤ s := hdq.trans hqs
  have hsub : Icc a d ⊆ Icc r s := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hds⟩
  have hpow : M ^ 3 ≤ scale ^ 2 := by
    refine (pow_le_pow_left₀ (zero_le_one.trans hM) hMscale 3).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans e.scale_ge_one),
      ← Real.rpow_natCast scale 2]
    exact Real.rpow_le_rpow_of_exponent_le e.scale_ge_one (by norm_num)
  have hel (t : ℝ) (ht : t ∈ Icc a d) :
      affineFrameEllipticity ((e.taylorFrame a).symm.trans (e.taylorFrame t)) < E₀ := by
    rcases hu.restarted_periodicLowFrequencyChart_elliptic_or_paid hν (hr.trans ha) had
      (hds.trans_lt hs) hM hE₀ hwindow scaleUnit (by rw [hunit]; exact e.scale_ge_one)
      (by rwa [hunit]) (by rwa [hunit]) 0 chart.center e.taylorFrame (e.taylor_chart_eq.mono hsub)
      (fun y hy => e.taylor_frame_det y (hsub hy)) with hsafe | hpaid
    · exact hsafe t ht
    · obtain ⟨_, _, w, hleft, _, _, _, _, hpay⟩ := hpaid
      let μ := dissipationMeasure T ν 0 u
      letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
      have howned : Ioc w.left w.right ⊆ Ioo r T := fun y hy =>
        ⟨(ha.trans_eq hleft.symm).trans_lt hy.1, hy.2.trans_lt w.rightLtTerminal⟩
      have hsmall := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono howned)).trans_lt htail
      exact (hsmall.not_ge hpay).elim
  obtain ⟨hmap, _, hflow, _⟩ := hu.restarted_periodicLowFrequencyChart_on_window (hr.trans ha) had
    (hds.trans_lt hs) scaleUnit chart.center e.taylorFrame (e.taylor_chart_eq.mono hsub)
    (fun t ht => e.taylor_frame_det t (hsub ht))
  have hclock : MapsTo clock (Icc 0 duration) (Icc r q) :=
    fun _ hτ => ⟨ha.trans (hmap hτ).1, (hmap hτ).2.trans hdq⟩
  have hframe (τ : ℝ) (hτ : τ ∈ Icc 0 duration) :
      ‖(frame τ).toContinuousLinearMap‖ ≤ E₀ ∧ ‖(frame τ).symm.toContinuousLinearMap‖ ≤ E₀ := by
    have hbound := (hel (clock τ) (hmap hτ)).le
    change max ‖(frame τ).toContinuousLinearMap‖ ‖(frame τ).symm.toContinuousLinearMap‖ ≤ E₀ at hbound
    exact max_le_iff.mp hbound
  have htime : MapsTo clock (Icc 0 duration) (Icc r s) := fun _ hτ => hsub (hmap hτ)
  have hclockC : ContinuousOn clock (Icc 0 duration) := fun τ _ =>
    (physicalTime_hasDerivAt scaleUnit a τ).continuousAt.continuousWithinAt
  have hc : ∀ n, ContinuousOn (fun t => c t n) (Icc r s) := fun n =>
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hcenter : ContinuousOn (chart.center ∘ clock) (Icc 0 duration) :=
    chart.centerContinuous.comp hclockC htime
  have he : ContinuousOn (fun τ => (frame τ).toContinuousLinearMap) (Icc 0 duration) :=
    fun τ hτ => (hflow τ hτ).2.continuousWithinAt
  let raw := affinePullbackMovingTest scaleUnit a (chart.center ∘ clock) frame
    (test.movingTaylorReceiverAt chart M c)
  let smoothChart := FloorTaylorChart.of_smooth_center radiusPos e.taylorChart.center e.taylorChart.centerContinuous
  have hchart' : chart = smoothChart := hchart
  have hχsmooth (t : ℝ) : ContDiff ℝ ∞ (fun x => chart.cutoff (t, x)) := by
    rw [hchart']
    exact FloorTaylorChart.contDiff_of_smooth_center_cutoff radiusPos
      e.taylorChart.center e.taylorChart.centerContinuous t
  have hDχ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2)
      (Icc r s ×ˢ univ) := by
    rw [hchart']
    exact FloorTaylorChart.continuousOn_of_smooth_center_fderiv radiusPos
      e.taylorChart.center e.taylorChart.centerContinuous
  obtain ⟨_, _, hraw, _, hΨ, hDΨ⟩ := test.affinePullbackTaylorReceiver_regular (M := M)
    chart hχsmooth hDχ c hc scaleUnit (chart.center ∘ clock) frame hcenter he htime
  have hsmooth (τ : ℝ) (hτ : τ ∈ Icc 0 duration) : ContDiff ℝ 1 (Ψ τ) := (hraw τ hτ).const_smul _
  have hΨC : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) (Icc 0 duration ×ˢ univ) := hΨ.const_smul _
  have hDΨC : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) (Icc 0 duration ×ˢ univ) := by
    refine (hDΨ.const_smul (scale⁻¹ ^ 3)).congr fun z hz => ?_
    change fderiv ℝ (fun y => scale⁻¹ ^ 3 • raw z.1 y) z.2 = _
    exact fderiv_const_smul ((hraw z.1 hz.1).differentiable one_ne_zero z.2) (scale⁻¹ ^ 3)
  have htest (τ : ℝ) (hτ : τ ∈ Icc 0 duration) :
      tsupport (Ψ τ) ⊆ box ∧ (∀ y ∈ tsupport (Ψ τ), ‖frame τ y‖ ≤ 1) ∧
        (∫ y, (‖Ψ τ y‖ + ‖fderiv ℝ (Ψ τ) y‖)) ≤ L := by
    let t := clock τ
    have ht : t ∈ Ico 0 T := ⟨hr.trans (htime hτ).1, (htime hτ).2.trans_lt hs⟩
    have hD (x : Space) : ‖fderiv ℝ (fun y => chart.cutoff (t, y)) x‖ ≤ Q * scale := by
      rw [hchart']
      simpa only [inv_inv] using hcut radiusPos e.taylorChart.center e.taylorChart.centerContinuous t x
    have hχ (x : Space) : |chart.cutoff (t, x)| ≤ 1 := by
      rw [hchart']
      exact FloorTaylorChart.abs_smooth_center_cutoff_le_one radiusPos e.taylorChart.center
        e.taylorChart.centerContinuous t x
    have hsupp (x : Space) : chart.cutoff (t, x) ≠ 0 → ‖x - chart.center t‖ ≤ scale⁻¹ := by
      rw [hchart']
      exact FloorTaylorChart.norm_sub_center_le_of_smooth_cutoff_ne_zero radiusPos e.taylorChart.center
        e.taylorChart.centerContinuous t x
    obtain ⟨_, _, hbox, hcore, _, hL⟩ := hcap e.scale_ge_one hM hMscale ht hterminal hE₀.le hQ test
      (frame τ) (hframe τ hτ).1 (hframe τ hτ).2 (chart.center t) (fun y => chart.cutoff (t, y))
      ((hχsmooth t).of_le (by simp)) hχ hD hsupp
      (hcross.taylorReceiver_le hprefix hr hs t (hclock hτ))
    simpa only [Ψ, affinePullbackMovingTest, hunit, Function.comp_apply,
      PeriodicRetainedTransitionTest.movingTaylorReceiverAt, t, clock, box, L] using And.intro hbox (And.intro hcore hL)
  exact ⟨hmap, hflow, hframe, hsmooth, fun τ hτ => (htest τ hτ).1, hΨC, hDΨC,
    fun τ hτ => (htest τ hτ).2.1, fun τ hτ => (htest τ hτ).2.2⟩

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
