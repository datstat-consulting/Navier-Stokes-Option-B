import PeriodicRecordedAffineAnnularCutoffMomentum

open scoped ContDiff

namespace NavierStokes

private theorem cutoff_force_combine
    (a σ : ℝ) (A : Space →L[ℝ] Space)
    (f lap p high low d stretch diff grad drift : Space)
    (hf : f = lap - p - high + low)
    (hDiff : A (σ • lap) = diff) (hGrad : A (σ • p) = grad)
    (hDrift : A d = -drift) :
    a • (stretch + A (σ • f + d)) =
      a • (stretch + diff - grad - drift) + -(a • A (σ • high)) + a • A (σ • low) := by
  simp only [hf, smul_add, smul_sub, map_add, map_sub, hDiff, hGrad, hDrift, smul_neg]
  abel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem terminalAnnular_frozenChart_cutoff_force
    (ν : ℝ) (scale : ℝˣ) (e : Space ≃L[ℝ] Space)
    (v : Space → Space) (p : Space → ℝ) (U : Space → Space)
    (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p)
    (center y : Space) (t a : ℝ) (high lowError : Space) :
    let σ := (scale : ℝ)⁻¹ ^ 2
    let B := parabolicFrame (fun _ => scale) (fun _ => e) t
    let F' := σ • (fderiv ℝ U center).comp e.toContinuousLinearMap
    let B' := (scale : ℝ)⁻¹ • F'
    let X := B y + center
    let D := fderiv ℝ v X
    let A := spatialTranspose B.toContinuousLinearMap
    let W : Velocity := fun q => A (v (B q.1 + center))
    let P : Pressure := fun q => p (B q.1 + center)
    let L := spatialTranspose (e.symm.toContinuousLinearMap.comp F')
    let low := parabolicAffineRemainderDrift scale e U center
    a • (spatialTranspose B' (v X) + A
        (σ • (ν • spatialLaplacian v X - spatialGradient p X - high + lowError) +
          D (B' y + σ • U center - σ • U X))) =
      a • (L (W (y, t)) + ν • affineDiffusion e W (y, t) - σ • spatialPressureGradient P (y, t) -
        spatialFDeriv W (y, t) (low y)) + -(a • A (σ • high)) + a • A (σ • lowError) := by
  intro σ B F' B' X D A W P L low
  have hStretch : spatialTranspose B' (v X) = L (W (y, t)) :=
    terminalAnnular_frameStretch scale e F' (v X) t
  have hLap : A (σ • (ν • spatialLaplacian v X)) = ν • affineDiffusion e W (y, t) :=
    terminalAnnular_metricDiffusion scale e ν center y t hv
  have hPressure : A (σ • spatialGradient p X) = σ • spatialPressureGradient P (y, t) := by
    rw [map_smul]
    congr 1
    exact (spatialPressureGradient_terminal_affineSlice (hp.differentiable (by simp)) B center y t).symm
  have hRelative : B' y + σ • U center - σ • U X = B (-(low y)) :=
    terminalAnnular_lowRelativeDrift scale e U center y t
  have hFDeriv (d : Space) : spatialFDeriv W (y, t) d = A (D (B d)) := by
    have hB := B.toContinuousLinearMap.hasFDerivAt (x := y) |>.add_const center
    have h := A.hasFDerivAt.comp y (((hv.differentiable (by simp) X).hasFDerivAt).comp y hB)
    exact congrArg (fun L : Space →L[ℝ] Space => L d) h.fderiv
  have hDrift : A (D (B' y + σ • U center - σ • U X)) = -spatialFDeriv W (y, t) (low y) := by
    rw [hRelative, ← hFDeriv, map_neg]
  rw [hStretch]
  exact cutoff_force_combine a σ A _ _ _ _ _ _ _ _ _ _ rfl hLap hPressure hDrift

#print axioms terminalAnnular_frozenChart_cutoff_force

end NavierStokes
