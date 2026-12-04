import PeriodicRecordedAffineAnnularFrozenMomentum

open scoped ContDiff

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- The frozen chart identity can be read using any time-dependent fields
    that agree with the actual pulled-back slice. -/
theorem terminalAnnular_frozenChart_cutoff_force_of_slice_eq
    (ν : ℝ) (scale : ℝˣ) (e : Space ≃L[ℝ] Space)
    (v : Space → Space) (p : Space → ℝ) (U : Space → Space)
    (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p)
    (center y : Space) (t a : ℝ) (high lowError : Space) (W : Velocity) (P : Pressure) :
    let σ := (scale : ℝ)⁻¹ ^ 2
    let B := parabolicFrame (fun _ => scale) (fun _ => e) t
    let F' := σ • (fderiv ℝ U center).comp e.toContinuousLinearMap
    let B' := (scale : ℝ)⁻¹ • F'
    let X := B y + center
    let D := fderiv ℝ v X
    let A := spatialTranspose B.toContinuousLinearMap
    let L := spatialTranspose (e.symm.toContinuousLinearMap.comp F')
    let low := parabolicAffineRemainderDrift scale e U center
    (fun x => W (x, t)) = (fun x => A (v (B x + center))) →
    (fun x => P (x, t)) = (fun x => p (B x + center)) →
    a • (spatialTranspose B' (v X) + A
        (σ • (ν • spatialLaplacian v X - spatialGradient p X - high + lowError) +
          D (B' y + σ • U center - σ • U X))) =
      a • (L (W (y, t)) + ν • affineDiffusion e W (y, t) - σ • spatialPressureGradient P (y, t) -
        spatialFDeriv W (y, t) (low y)) + -(a • A (σ • high)) + a • A (σ • lowError) := by
  intro σ B F' B' X D A L low hW hP
  let V₀ : Velocity := fun q => A (v (B q.1 + center))
  let Q₀ : Pressure := fun q => p (B q.1 + center)
  have hValue : W (y, t) = V₀ (y, t) := congrFun hW y
  have hLap : affineDiffusion e W (y, t) = affineDiffusion e V₀ (y, t) := by
    unfold affineDiffusion spatialFDeriv
    simp only [V₀, hW]
  have hGrad : spatialPressureGradient P (y, t) = spatialPressureGradient Q₀ (y, t) :=
    congrArg (fun pf : Space → ℝ => fun i : Fin 3 => fderiv ℝ pf y (basis i)) hP
  have hDrift : spatialFDeriv W (y, t) (low y) = spatialFDeriv V₀ (y, t) (low y) :=
    congrArg (fun vf : Space → Space => fderiv ℝ vf y (low y)) hW
  rw [hValue, hLap, hGrad, hDrift]
  exact terminalAnnular_frozenChart_cutoff_force ν scale e v p U hv hp center y t a high lowError

#print axioms terminalAnnular_frozenChart_cutoff_force_of_slice_eq

end NavierStokes
