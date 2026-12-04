import PeriodicMovingTaylorReceiver

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 2000000 in
/-- The compact moving receiver is exactly the physical test in the
    retained two-low Taylor source pairing. -/
theorem SolvesOn.movingTaylorReceiverAt_pairing
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s radius t M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Icc r s) (htreg : t ∈ Ico 0 T)
    (test : PeriodicRetainedTransitionTest K N E L) (chart : FloorTaylorChart r s radius) :
    let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
    let U := periodicLowFrequencyVelocity M (fun x => u (x, t))
    (⟪periodicFloorTaylorSourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector (c t) (chart.center t) (fun x => chart.cutoff (t, x)),
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re =
    cellIntegral 0 (fun x => dotVelocity (test.movingTaylorReceiverAt chart M c t x)
      (spatialAffineRemainder U (chart.center t) (x - chart.center t))) := by
  intro c U
  have hχ : Continuous (fun x => chart.cutoff (t, x)) := by
    apply continuousOn_univ.mp
    exact chart.cutoffContinuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩)
  have hpair := hu.floorTaylorSourceTest_pairing_eq_taylor htreg M test.shells N E test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound test.selector (chart.center t) (fun x => chart.cutoff (t, x)) hχ
  rw [hpair]
  congr 1
  funext x
  simp only [PeriodicRetainedTransitionTest.movingTaylorReceiverAt, dotVelocity,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, c, U]

end NavierStokes
