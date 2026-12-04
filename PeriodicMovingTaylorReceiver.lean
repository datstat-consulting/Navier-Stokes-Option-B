import PeriodicMovingReceiverDerivative
import PeriodicSmoothTaylorChart

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- The retained two-low receiver localized by the physical Taylor cutoff. -/
noncomputable def PeriodicRetainedTransitionTest.movingTaylorReceiverAt
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L r s radius : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (chart : FloorTaylorChart r s radius)
    (M : ℝ) (c : ℝ → WaveVector → ComplexVelocity) (t : ℝ) (x : Space) : Space :=
  chart.cutoff (t, x) • periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound test.selector (c t) x

set_option maxHeartbeats 3500000 in
/-- The physical receiver extracted from a retained transition test is a
    compactly supported moving test with a jointly continuous derivative. -/
theorem PeriodicRetainedTransitionTest.movingTaylorReceiverAt_regular
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L r s radius : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (chart : FloorTaylorChart r s radius)
    (hχsmooth : ∀ t, ContDiff ℝ ∞ (fun x => chart.cutoff (t, x)))
    (hDχ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2)
      (Icc r s ×ˢ (univ : Set Space)))
    (M : ℝ) (c : ℝ → WaveVector → ComplexVelocity)
    (hc : ∀ n, ContinuousOn (fun t => c t n) (Icc r s)) :
    let Ψ := test.movingTaylorReceiverAt chart M c
    ∃ C : Set Space, IsCompact C ∧
      (∀ t ∈ Icc r s, ContDiff ℝ 1 (Ψ t)) ∧
      (∀ t ∈ Icc r s, tsupport (Ψ t) ⊆ C) ∧
      ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) (Icc r s ×ˢ (univ : Set Space)) ∧
      ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) (Icc r s ×ˢ (univ : Set Space)) := by
  intro Ψ
  let R (t : ℝ) := periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound test.selector (c t)
  have hR (t : ℝ) : ContDiff ℝ ∞ (R t) := smooth_periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound test.selector (c t)
  have hRc : ContinuousOn (fun z : ℝ × Space => R z.1 z.2) (Icc r s ×ˢ (univ : Set Space)) :=
    continuousOn_periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector test.selectorMeasurable test.selectorBound c hc
  have hRD : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (R z.1) z.2) (Icc r s ×ˢ (univ : Set Space)) :=
    continuousOn_fderiv_periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector test.selectorMeasurable test.selectorBound c hc
  obtain ⟨C, hC, hzero⟩ := chart.cutoffCompact
  refine ⟨C, hC, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact ((hχsmooth t).smul (hR t)).of_le (by simp)
  · intro t ht
    apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra hxC
    apply hx
    change chart.cutoff (t, x) • R t x = 0
    rw [hzero t ht x hxC, zero_smul]
  · exact chart.cutoffContinuous.smul hRc
  · have hderiv (z : ℝ × Space) : fderiv ℝ (Ψ z.1) z.2 =
        chart.cutoff z • fderiv ℝ (R z.1) z.2 +
          (fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2).smulRight (R z.1 z.2) := by
      change fderiv ℝ (fun x => chart.cutoff (z.1, x) • R z.1 x) z.2 = _
      exact fderiv_fun_smul ((hχsmooth z.1).differentiable (by simp) z.2) ((hR z.1).differentiable (by simp) z.2)
    simp_rw [hderiv]
    have hright := ((ContinuousLinearMap.smulRightL ℝ Space Space).continuous.comp_continuousOn hDχ).clm_apply hRc
    exact (chart.cutoffContinuous.smul hRD).add hright

end NavierStokes
