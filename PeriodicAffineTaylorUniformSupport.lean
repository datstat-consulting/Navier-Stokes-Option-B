import PeriodicAffineReceiverFamilySupport
import PeriodicMovingTaylorReceiver

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 2200000 in
/-- All retained Taylor receivers on one chart share a compact support
    after affine pullback, independently of the mask and Fourier section. -/
theorem FloorTaylorChart.exists_uniform_affineTaylorReceiver_support
    {r s radius l h origin : ℝ} (chart : FloorTaylorChart r s radius)
    (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center (Icc l h))
    (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc l h))
    (hclock : MapsTo (physicalTime scale origin) (Icc l h) (Icc r s)) :
    ∃ C : Set Space, IsCompact C ∧
      ∀ (K : Finset ℤ) (N : ℕ) (E : Finset WaveVector) (L M : ℝ)
        (test : PeriodicRetainedTransitionTest K N E L) (c : ℝ → WaveVector → ComplexVelocity),
      ∀ t ∈ Icc l h,
        tsupport (affinePullbackMovingTest scale origin center e (test.movingTaylorReceiverAt chart M c) t) ⊆ C := by
  obtain ⟨K₀, hK₀, hzero⟩ := chart.cutoffCompact
  obtain ⟨C, hC, hfamily⟩ := affinePullbackMovingTest_uniform_support_for_family scale center e hc he hclock K₀ hK₀
  refine ⟨C, hC, ?_⟩
  intro K N E L M test c t ht
  apply hfamily (test.movingTaylorReceiverAt chart M c) ?_ t ht
  intro q hq
  apply closure_minimal _ hK₀.isClosed
  intro x hx
  by_contra hxK
  apply hx
  simp only [PeriodicRetainedTransitionTest.movingTaylorReceiverAt, hzero q hq x hxK, zero_smul]

end NavierStokes
