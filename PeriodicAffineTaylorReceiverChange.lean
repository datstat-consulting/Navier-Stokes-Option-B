import PeriodicAffineTaylorChange

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- The retained Taylor source charge is the same physical work written
    in the moving affine cell, with its scaling factor. -/
theorem SolvesOn.movingTaylorReceiverAt_affine_change
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s radius origin θ M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (e : ℝ → Space ≃L[ℝ] Space)
    (hdet : LinearMap.det (e θ).toLinearEquiv.toLinearMap = 1)
    (ht : physicalTime scale origin θ ∈ Icc r s) (htreg : physicalTime scale origin θ ∈ Ico 0 T)
    (test : PeriodicRetainedTransitionTest K N E L) (chart : FloorTaylorChart r s radius) :
    let q := physicalTime scale origin θ
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let U := periodicLowFrequencyVelocity M (fun x => u (x, q))
    let center := chart.center ∘ physicalTime scale origin
    (∫ y in affinePosition scale (chart.center q) (e θ) ⁻¹' periodicCell 0,
      dotVelocity (affinePullbackMovingTest scale origin center e (test.movingTaylorReceiverAt chart M c) θ y)
        (parabolicAffineRemainderDrift scale (e θ) U (chart.center q) y)) =
    (scale : ℝ) ^ 2 *
      (⟪periodicFloorTaylorSourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
        test.maskBound test.selector (c q) (chart.center q) (fun x => chart.cutoff (q, x)),
        normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ).re := by
  intro q c U center
  have hχ : Continuous (fun x => chart.cutoff (q, x)) := by
    apply continuousOn_univ.mp
    exact chart.cutoffContinuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩)
  have hΨ : Continuous (test.movingTaylorReceiverAt chart M c q) := by
    change Continuous (fun x => chart.cutoff (q, x) •
      periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
        test.maskBound test.selector (c q) x)
    exact hχ.smul (smooth_periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector (c q)).continuous
  have hU : ContDiff ℝ 1 U := (smooth_periodicLowFrequencyVelocity M (fun x => u (x, q))).of_le (by simp)
  have hchange := affinePullbackMovingTest_taylor_change scale hscale origin center e θ hdet
    (test.movingTaylorReceiverAt chart M c) hΨ U hU
  have hpair := hu.movingTaylorReceiverAt_pairing (M := M) ht htreg test chart
  change (∫ y in affinePosition scale (chart.center q) (e θ) ⁻¹' periodicCell 0,
      dotVelocity (affinePullbackMovingTest scale origin center e (test.movingTaylorReceiverAt chart M c) θ y)
        (parabolicAffineRemainderDrift scale (e θ) U (chart.center q) y)) =
    (scale : ℝ) ^ 2 * cellIntegral 0 (fun x => dotVelocity (test.movingTaylorReceiverAt chart M c q x)
      (spatialAffineRemainder U (chart.center q) (x - chart.center q))) at hchange
  rw [hpair]
  exact hchange

end NavierStokes
