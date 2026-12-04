import PeriodicLowCutoffStoppedDrift

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 5000000 in
/-- Along a regular physical clock, the cutoff of the actual periodic
    low-frequency chart remainder is continuous as a Schwartz family. -/
theorem SolvesOn.continuous_periodicLowCutoffTaylorCoefficients
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    {X : Type*} [TopologicalSpace X] {s : ℝ} (hs : s < T)
    (clock : X → ℝ) (hclock : Continuous clock) (hclock_mem : ∀ t, clock t ∈ Icc 0 s)
    (a M : ℝ) (e : X → Space ≃L[ℝ] Space)
    (he : Continuous (fun t => (e t).toContinuousLinearMap))
    (heInv : Continuous (fun t => (e t).symm.toContinuousLinearMap))
    (center : X → Space) (hcenter : Continuous center)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    Continuous (fun t => periodicLowCutoffTaylorCoefficients χ hχ hc a M (e t) (center t)
      (fun x => u (x, clock t))) := by
  let S := annularCutoffModes M
  let τ (t : X) := periodicLowParameters S a (e t) (center t)
    (velocityFourierCoeff (fun x => u (x, clock t)))
  have hτ : Continuous τ := by
    apply continuous_periodicLowParameters S a he heInv hcenter
    intro k _
    exact (hu.continuousOn_velocityFourierCoeff hs k).comp_continuous hclock hclock_mem
  have h := continuous_schwartzCutoffDrift hτ χ hχ hc
    (smooth_affineTaylorDrift (smooth_periodicLowVelocityFromParameters S))
  exact h

end NavierStokes
