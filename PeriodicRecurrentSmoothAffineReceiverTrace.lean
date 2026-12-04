import PeriodicRecurrentSmoothAffineReceiverCap
import PeriodicAffineMovingUniformHorizon

open MeasureTheory Set

namespace NavierStokes.RecurrentBlockBandExit.RegeneratedRetest

local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

set_option maxHeartbeats 3000000 in
/-- The normalized signed affine work of the selected smooth receiver has
    one finite Fourier approximation on all selected short windows of a
    fixed regular prefix. The root threshold is independent of that prefix. -/
theorem exists_smooth_primary_affineTaylorReceiver_uniform_shortTrace
    {T ν r terminal E₀ window ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : r ∈ Ico 0 T) (hterminal : 0 ≤ terminal) (hE₀ : 1 < E₀)
    (hwindow : 0 < window) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ s < T, ∃ modes : Finset WaveVector, (0 : WaveVector) ∉ modes ∧
      ∀ {scale B floor charge detector testConstant aboveTestConstant b payment q a d : ℝ}
        {seeds : Finset WaveVector}
        {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
        {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
        {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
        {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {active : Register} {i : CellLabel},
      Λ ≤ scale → max 0 floor = scale ^ (5 / 9 : ℝ) →
      ret.PrefixReceiverBound S hS terminal → ret.FirstCrossing S hS active i q →
      (dissipationMeasure T ν 0 u (Ioo r T)).toReal < affineFramePayment ν E₀ window →
      r ≤ a → a ≤ d → d ≤ q → scale ^ 2 * (d - a) ≤ window →
      ∀ (scaleUnit : ℝˣ), (scaleUnit : ℝ) = scale →
      let radiusPos := inv_pos.mpr (zero_lt_one.trans_le e.scale_ge_one)
      e.taylorChart = FloorTaylorChart.of_smooth_center radiusPos e.taylorChart.center e.taylorChart.centerContinuous →
      let clock := physicalTime scaleUnit a
      let duration := (scaleUnit : ℝ) ^ 2 * (d - a)
      let frame (τ : ℝ) := (e.taylorFrame a).symm.trans (e.taylorFrame (clock τ))
      let M := max 0 floor
      let chart := e.taylorChart
      let center := chart.center ∘ clock
      let test := ret.cellTest active (S active) (hS active) i
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let Ψ (τ : ℝ) (y : Space) := scale⁻¹ ^ 3 • affinePullbackMovingTest scaleUnit a
        center frame (test.movingTaylorReceiverAt chart M c) τ y
      scale * highVelocityEnergy (fun x => u (x, r)) M ≤ ε ∧
      ∀ z ∈ Icc 0 duration,
        |(∫ τ in 0..z, parabolicAffineMovingLowSourceTrace scaleUnit a M u center frame Ψ τ) -
          (∫ τ in 0..z, parabolicAffineMovingLowFourierTrace modes scaleUnit a M u center frame Ψ τ)| ≤ ε := by
  obtain ⟨L, hL, hcap⟩ := exists_smooth_primary_affineTaylorReceiver_prefix_bounds hu hν hterminal hE₀ hwindow
  let η := ε / (1 + window)
  have hden : 0 < 1 + window := by positivity
  have hη : 0 < η := div_pos hε hden
  have hηε : η ≤ ε := div_le_self hε.le (le_add_of_nonneg_right hwindow.le)
  obtain ⟨Λ, hΛ, htruncation⟩ := hu.exists_recurrent_affineLow_cutoff_uniform_horizon
    (θ := 5 / 9) (R := 1) hν.le hr (by norm_num) (by norm_num) hE₀.le hL hη
  refine ⟨Λ, hΛ, ?_⟩
  intro s hs
  obtain ⟨modes₀, hcut⟩ := htruncation s hs
  let modes := modes₀.erase 0
  refine ⟨modes, Finset.notMem_erase _ _, ?_⟩
  intro scale B floor charge detector testConstant aboveTestConstant b payment q a d seeds e regs basePoint ret S hS active i
    hscale hMroot hprefix hcross htail ha had hdq hshort scaleUnit hunit radiusPos hsmoothChart
    clock duration frame M chart center test c Ψ
  have hM : 1 ≤ M := by
    dsimp only [M]
    rw [hMroot]
    exact Real.one_le_rpow e.scale_ge_one (by norm_num)
  have hMscale : M ≤ scale ^ (5 / 9 : ℝ) := hMroot.le
  obtain ⟨hclock, hflow, hframe, hΨsmooth, hΨsupport, hΨ, hDΨ, hcore, hnorm⟩ :=
    hcap hr.1 hs hM hMscale hprefix hcross htail ha had hdq hshort scaleUnit hunit hsmoothChart
  obtain ⟨hreset, hpoint⟩ := hcut scaleUnit (by rwa [hunit])
  refine ⟨?_, ?_⟩
  · exact (by simpa only [hunit, ← hMroot] using hreset :
      scale * highVelocityEnergy (fun x => u (x, r)) M ≤ η).trans hηε
  have hqs : q ≤ s := by
    obtain ⟨stop, hstop, hq, _⟩ := hcross
    exact hq.2.le.trans hstop.2
  have hclock' : MapsTo clock (Icc 0 duration) (Icc 0 s) := fun _ ht =>
    ⟨hr.1.trans (ha.trans (hclock ht).1), (hclock ht).2.trans (hdq.trans hqs)⟩
  have hclockT : MapsTo clock (Icc 0 duration) (Ico 0 T) := fun _ ht =>
    ⟨(hclock' ht).1, (hclock' ht).2.trans_lt hs⟩
  have hduration : duration ≤ window := by simpa only [duration, hunit] using hshort
  have hduration₀ : 0 ≤ duration := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr had)
  have hc : ContinuousOn center (Icc 0 duration) := fun t ht => (hflow t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (frame t).toContinuousLinearMap) (Icc 0 duration) :=
    fun t ht => (hflow t ht).2.continuousWithinAt
  let box : Set Space := Icc (fun _ => -E₀) (fun _ => E₀)
  have hbox : IsCompact box := isCompact_Icc
  let f := parabolicAffineMovingLowSourceTrace scaleUnit a M u center frame Ψ
  let g := parabolicAffineMovingLowFourierTrace modes₀ scaleUnit a M u center frame Ψ
  have hf : ContinuousOn f (Icc 0 duration) :=
    hu.continuousOn_parabolicAffineMovingLowSourceTrace hν.le hM hduration₀ scaleUnit center frame hclockT
      hc he Ψ box hbox hΨsmooth hΨsupport hΨ hDΨ
  have hg : ContinuousOn g (Icc 0 duration) :=
    hu.continuousOn_parabolicAffineMovingLowFourierTrace hν.le hM hduration₀ modes₀ scaleUnit center frame hclockT
      hc he Ψ box hbox hΨsupport hΨ hDΨ
  intro z hz
  have hsub : Icc 0 z ⊆ Icc 0 duration := Icc_subset_Icc_right hz.2
  have hfi : IntervalIntegrable f volume 0 z := (hf.mono hsub).intervalIntegrable_of_Icc hz.1
  have hgi : IntervalIntegrable g volume 0 z := (hg.mono hsub).intervalIntegrable_of_Icc hz.1
  have hdifference (t : ℝ) (ht : t ∈ Icc 0 z) : ‖f t - g t‖ ≤ η := by
    have ht' := hsub ht
    have hcompact : HasCompactSupport (Ψ t) := hbox.of_isClosed_subset (isClosed_tsupport _) (hΨsupport t ht')
    have htest := hpoint (clock t) (hclock' ht') (frame t) (hframe t ht').1 (hframe t ht').2
      (center t) (Ψ t) (hΨsmooth t ht') hcompact (hcore t ht') (hnorm t ht')
    simpa only [f, g, parabolicAffineMovingLowSourceTrace, parabolicAffineMovingLowFourierTrace,
      parabolicAffineLowSourceTrace, parabolicAffineLowFourierTrace, Real.norm_eq_abs, hunit, ← hMroot,
      clock, M] using htest
  have hbound : |(∫ t in 0..z, f t) - ∫ t in 0..z, g t| ≤ ε := by
    rw [← intervalIntegral.integral_sub hfi hgi, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ t in 0..z, ‖f t - g t‖ := intervalIntegral.norm_integral_le_integral_norm hz.1
      _ ≤ ∫ _ in 0..z, η := intervalIntegral.integral_mono_on hz.1 (hfi.sub hgi).norm intervalIntegrable_const hdifference
      _ ≤ ε := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        dsimp only [η]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hden).mpr
        nlinarith only [mul_le_mul_of_nonneg_right (hz.2.trans hduration) hε.le, hε.le]
  have herase : (∫ t in 0..z, parabolicAffineMovingLowFourierTrace modes scaleUnit a M u center frame Ψ t) =
      ∫ t in 0..z, g t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hz.1] at ht
    exact hu.affineLowFourierTrace_erase_zero hν hmean modes₀ scaleUnit center frame (Ψ t) (hclockT (hsub ht))
  rw [herase]
  exact hbound

end NavierStokes.RecurrentBlockBandExit.RegeneratedRetest
