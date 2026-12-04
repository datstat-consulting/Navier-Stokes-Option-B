import PeriodicAffineNonDriftDiffusionSplit
import PeriodicAffineLowCutoffShell

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

/-- The physical high-frequency velocity advects the affine one-form. -/
noncomputable def periodicAffineLowCutoffHighConvection
    (M : ℝ) (scale : ℝˣ) (origin : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (z : Spacetime) : Space :=
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center B u
  let a : ℝ := scale
  let U := periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))
  let high := u (affineSpacetime clock center B z) - U (affineSpacetime clock center B z).1
  show Space from -(χ z.1 • spatialFDeriv W z (a⁻¹ • (F z.2).symm high))

/-- Terms created in the transition of the spatial cutoff. -/
noncomputable def periodicAffineLowCutoffShellSource
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (p : Pressure) (z : Spacetime) : Space :=
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center B u
  let P := affinePressure clock center B p
  let a : ℝ := scale
  let U := periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))
  let low := parabolicAffineRemainderDrift a (F z.2) U (center z.2)
  affineLowFrequencyCutoffResidual (F z.2) ν (a⁻¹ ^ 2) χ W P low z

/-- The non-drift tail splits exactly into high convection and the
    cutoff-shell residual. -/
theorem periodicAffineLowCutoffNonDriftTail_eq_high_add_shell
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : Space → ℝ) (u : Velocity) (p : Pressure) (z : Spacetime) :
    periodicAffineLowCutoffNonDriftTail ν M scale origin F center χ u p z =
      periodicAffineLowCutoffHighConvection M scale origin F center χ u z +
        periodicAffineLowCutoffShellSource ν M scale origin F center χ u p z := by
  unfold periodicAffineLowCutoffNonDriftTail periodicAffineLowCutoffHighConvection
    periodicAffineLowCutoffShellSource
  dsimp only
  abel

set_option maxHeartbeats 5000000 in
/-- The cutoff-shell residual vanishes where the cutoff is locally zero
    or locally one, on every regular physical time slice. -/
theorem SolvesOn.periodicAffineLowCutoffShellSource_zero_of_locally_constant
    {T ν M origin : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (χ : Space → ℝ)
    (z : Spacetime) (ht : physicalTime scale origin z.2 ∈ Ico 0 T)
    {c : ℝ} (hc : c = 0 ∨ c = 1) (hconst : χ =ᶠ[𝓝 z.1] fun _ => c) :
    periodicAffineLowCutoffShellSource ν M scale origin F center χ u p z = 0 := by
  let clock := physicalTime scale origin
  let B := parabolicFrame (fun _ => scale) F
  let W := affineOneForm clock center B u
  let P := affinePressure clock center B p
  let low := parabolicAffineRemainderDrift scale (F z.2)
    (periodicLowFrequencyVelocity M (fun x => u (x, clock z.2))) (center z.2)
  have hpos : ContDiff ℝ ∞ (fun x : Space => B z.2 x + center z.2) :=
    (B z.2).contDiff.add contDiff_const
  have hW : DifferentiableAt ℝ (fun y => W (y, z.2)) z.1 := by
    have hWs : ContDiff ℝ ∞ (fun y : Space => W (y, z.2)) :=
      (spatialTranspose (B z.2).toContinuousLinearMap).contDiff.comp
        ((smooth_space_slice hu.velocitySmooth ht).comp hpos)
    exact (hWs.differentiable (by simp)) z.1
  change affineLowFrequencyCutoffResidual (F z.2) ν ((scale : ℝ)⁻¹ ^ 2) χ W P low z = 0
  exact affineLowFrequencyCutoffResidual_zero_of_locally_constant low (F z.2) ν
    ((scale : ℝ)⁻¹ ^ 2) z hW hc hconst

end NavierStokes
