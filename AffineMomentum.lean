import AffineOneForm
import DissipationScaling

/-!
# Exact momentum in a moving affine chart

The spatial map includes both the passage to the affine coordinates
and the spatial dilation. The clock derivative multiplies the physical
convection, viscosity, and pressure terms. The derivative of the map
adds the chart drift and the derivative of its transpose adds stretching.
-/

open Set
open scoped ContDiff

namespace NavierStokes

theorem SolvesOn.affineOneForm_hasDerivWithinAt {T ν τ clock' : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (clock : ℝ → ℝ) (center : ℝ → Space) (B : ℝ → Space ≃L[ℝ] Space)
    {J : Set ℝ} (hτ : τ ∈ J) (hclockMap : MapsTo clock J (Ico 0 T))
    {center' : Space} {B' : Space →L[ℝ] Space}
    (hclock : HasDerivWithinAt clock clock' J τ)
    (hcenter : HasDerivWithinAt center center' J τ)
    (hB : HasDerivWithinAt (fun s => (B s).toContinuousLinearMap) B' J τ)
    (y : Space) :
    let z : Spacetime := (y, τ)
    let W := affineOneForm clock center B u
    let P := affinePressure clock center B p
    let e := B τ
    HasDerivWithinAt (fun s => W (y, s))
      (spatialTranspose B' (spatialTranspose e.symm.toContinuousLinearMap (W z)) +
        spatialFDeriv W z (e.symm (B' y + center')) +
        clock' • (ν • affineDiffusion e W z - spatialPressureGradient P z -
          spatialFDeriv W z (affineSharp e (W z)))) J τ := by
  intro z W P e
  let x := affineSpacetime clock center B z
  let v := B' y + center'
  let L := spatialTranspose e.toContinuousLinearMap
  let D := fderivWithin ℝ u (before T) x
  have ht := hclockMap hτ
  have hx : x ∈ before T := (mem_before x T).mpr ht
  have hpos : HasDerivWithinAt (fun s => affineSpacetime clock center B (y, s)) (v, clock') J τ := by
    have hlin : HasDerivWithinAt (fun s => B s y) (B' y) J τ := by
      simpa only [map_zero, add_zero] using hB.clm_apply (hasDerivWithinAt_const τ J y)
    exact (hlin.add hcenter).prodMk hclock
  have hphys : HasDerivWithinAt (fun s => u (affineSpacetime clock center B (y, s))) (D (v, clock')) J τ :=
    ((hu.velocitySmooth.differentiableOn (by simp)) x hx).hasFDerivWithinAt.comp_hasDerivWithinAt
      τ hpos (fun s hs => (mem_before _ T).mpr (hclockMap hs))
  have htranspose : HasDerivWithinAt (fun s => spatialTranspose (B s).toContinuousLinearMap)
      (spatialTranspose B') J τ :=
    spatialTranspose.hasFDerivAt.comp_hasDerivWithinAt τ hB
  have h := htranspose.clm_apply hphys
  change HasDerivWithinAt (fun s => W (y, s)) (spatialTranspose B' (u x) + L (D (v, clock'))) J τ at h
  have hmomentum : D (0, 1) = ν • laplacian u x (before T) - gradient p x (before T) - D (u x, 0) :=
    eq_sub_iff_add_eq.mpr (hu.momentum x hx)
  have hv : (v, clock') = (v, (0 : ℝ)) + clock' • ((0 : Space), (1 : ℝ)) := by
    ext i <;> simp
  have hU : spatialTranspose e.symm.toContinuousLinearMap (W z) = u x :=
    spatialTranspose_symm_apply e (u x)
  have hsharp : affineSharp e (W z) = e.symm (u x) :=
    affineSharp_spatialTranspose e (u x)
  have hDrift : spatialFDeriv W z (e.symm v) = L (D (v, 0)) := by
    have h₁ := affineOneForm_spatialFDeriv hu.velocitySmooth clock center B z ht (e.symm v)
    change spatialFDeriv W z (e.symm v) = L (D (e (e.symm v), 0)) at h₁
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h₁
  have hAdv : spatialFDeriv W z (affineSharp e (W z)) = L (D (u x, 0)) := by
    rw [hsharp]
    have h₁ := affineOneForm_spatialFDeriv hu.velocitySmooth clock center B z ht (e.symm (u x))
    change spatialFDeriv W z (e.symm (u x)) = L (D (e (e.symm (u x)), 0)) at h₁
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h₁
  have hDiff : affineDiffusion e W z = L (laplacian u x (before T)) :=
    affineOneForm_diffusion hu.velocitySmooth clock center B z ht
  have hPressure : spatialPressureGradient P z = L (gradient p x (before T)) :=
    affinePressure_spatialGradient hu.pressureSmooth clock center B z ht
  have hDeriv : L (D (v, clock')) = spatialFDeriv W z (e.symm v) +
      clock' • (ν • affineDiffusion e W z - spatialPressureGradient P z -
        spatialFDeriv W z (affineSharp e (W z))) := by
    rw [hv, map_add, map_smul, map_add, map_smul, hmomentum, ← hDrift]
    rw [map_sub, map_sub, map_smul, ← hDiff, ← hPressure, ← hAdv]
  rw [← hU, hDeriv, ← add_assoc] at h
  exact h

end NavierStokes
