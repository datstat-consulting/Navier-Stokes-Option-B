import PeriodicAffinePullbackCore
import PeriodicMovingTaylorReceiver

open Set

namespace NavierStokes

/-- A globally localized physical Taylor cutoff gives the same normalized
    affine core for every retained receiver, mask and selector. -/
theorem PeriodicRetainedTransitionTest.affineTaylorReceiver_core_of_global_cutoff
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L r s radius R origin t M : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (chart : FloorTaylorChart r s radius)
    (scale : ℝˣ) (ha : 0 < (scale : ℝ)) (center : ℝ → Space)
    (frame : ℝ → Space ≃L[ℝ] Space) (c : ℝ → WaveVector → ComplexVelocity)
    (hcutoff : ∀ x, chart.cutoff (physicalTime scale origin t, x) ≠ 0 →
      ‖x - center t‖ ≤ (scale : ℝ)⁻¹ * R) :
    ∀ y ∈ tsupport (affinePullbackMovingTest scale origin center frame
      (test.movingTaylorReceiverAt chart M c) t), ‖frame t y‖ ≤ R := by
  apply affinePullbackMovingTest_core_of_physical_support scale ha center frame
  intro x hx
  apply hcutoff x
  intro hzero
  apply hx
  simp [PeriodicRetainedTransitionTest.movingTaylorReceiverAt, hzero]

end NavierStokes
