import PeriodicMovingTaylorUniformC1
import PeriodicSmoothTaylorCutoffBound

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- Every smooth compact Taylor chart has a receiver C¹ bound that is
    uniform over the retained section and mask. -/
theorem SolvesOn.exists_uniform_movingTaylorReceiver_C1
    {T ν r s radius : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (M : ℝ) (N : ℕ)
    (chart : FloorTaylorChart r s radius)
    (hχsmooth : ∀ t, ContDiff ℝ ∞ (fun x => chart.cutoff (t, x)))
    (hDχ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun x => chart.cutoff (z.1, x)) z.2)
      (Icc r s ×ˢ (univ : Set Space))) :
    ∃ D > (0 : ℝ), ∀ t ∈ Ico 0 T, t ∈ Icc r s → ∀ (K : Finset ℤ) (E : Finset WaveVector) (L : ℝ)
      (test : PeriodicRetainedTransitionTest K N E L) (x : Space),
      let c (q : ℝ) := velocityFourierCoeff (fun y => u (y, q))
      ‖test.movingTaylorReceiverAt chart M c t x‖ ≤ D ∧
      ‖fderiv ℝ (test.movingTaylorReceiverAt chart M c t) x‖ ≤ D := by
  obtain ⟨Q₀, hQ₀, Q₁, hQ₁, hχ, hDχbound⟩ := chart.exists_uniform_cutoff_C1_bounds hDχ
  exact hu.exists_uniform_movingTaylorReceiver_C1_of_energy hν M N chart hχsmooth Q₀ Q₁ hQ₀ hQ₁ hχ hDχbound

end NavierStokes
