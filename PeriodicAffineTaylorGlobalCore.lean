import PeriodicAffineTaylorCore
import PeriodicSmoothTaylorGlobalChart

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- An inverse-scale physical cutoff gives one prescribed affine core for
    every retained Taylor receiver on the moving chart. -/
theorem exists_smoothTaylorChart_with_affine_cores
    {r s R duration origin : ℝ} (hR : 0 < R) (scale : ℝˣ) (ha : 0 < (scale : ℝ))
    (physicalCenter : ℝ → Space) (hc : ContinuousOn physicalCenter (Icc r s))
    (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (hcenter : ∀ t ∈ Icc 0 duration, physicalCenter (physicalTime scale origin t) = center t) :
    ∃ chart : FloorTaylorChart r s ((scale : ℝ)⁻¹ * R), chart.center = physicalCenter ∧
      (∀ t, ContDiff ℝ ∞ (fun x => chart.cutoff (t, x))) ∧
      ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2)
        (Icc r s ×ˢ (univ : Set Space)) ∧
      (∀ t, chart.cutoff (t, physicalCenter t) = 1) ∧
      ∀ t ∈ Icc 0 duration, ∀ (K : Finset ℤ) (N : ℕ) (E : Finset WaveVector) (L M : ℝ)
        (test : PeriodicRetainedTransitionTest K N E L) (c : ℝ → WaveVector → ComplexVelocity),
        ∀ y ∈ tsupport (affinePullbackMovingTest scale origin center frame
          (test.movingTaylorReceiverAt chart M c) t), ‖frame t y‖ ≤ R := by
  obtain ⟨chart, hcchart, hsmooth, hD, hone, hglobal⟩ :=
    FloorTaylorChart.exists_smooth_global_of_center (mul_pos (inv_pos.mpr ha) hR) physicalCenter hc
  refine ⟨chart, hcchart, hsmooth, hD, hone, ?_⟩
  intro t ht K N E L M test c
  apply test.affineTaylorReceiver_core_of_global_cutoff chart scale ha center frame c
  intro x hx
  simpa only [hcenter t ht] using hglobal (physicalTime scale origin t) x hx

end NavierStokes
