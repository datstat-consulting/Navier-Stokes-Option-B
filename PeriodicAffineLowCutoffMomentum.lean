import PeriodicLowFrequencyTransport
import AffineLocalizedMomentum

open Filter Set
open scoped ContDiff Topology

namespace NavierStokes

/-- The terms created by cutting off the low-frequency one-form equation.
    The last term retains the part of the Taylor drift outside the cutoff. -/
noncomputable def affineLowFrequencyCutoffResidual
    (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (χ : Space → ℝ)
    (W : Velocity) (P : Pressure) (low : Space → Space) (z : Spacetime) : Space :=
  let V : Velocity := fun q => χ q.1 • W q
  fderiv ℝ χ z.1 (low z.1) • W z -
    ν • affineDiffusionCutoffError e χ W z +
    (σ * P z) • (fun i => fderiv ℝ χ z.1 (basis i)) -
    spatialFDeriv V z ((1 - χ z.1) • low z.1)

set_option maxHeartbeats 6000000 in
/-- The actual periodic low-frequency one-form equation after a spatial
    cutoff. The uncut high-frequency source and every cutoff term remain
    explicit. -/
theorem SolvesOn.parabolicOneForm_lowFrequency_cutoff_hasDerivWithinAt
    {T ν τ origin M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) {J : Set ℝ}
    (hτ : τ ∈ J) (hclockMap : MapsTo (physicalTime scale origin) J (Ico 0 T))
    (hcenter : HasDerivWithinAt center
      ((scale : ℝ)⁻¹ ^ 2 • periodicLowFrequencyVelocity M
        (fun x => u (x, physicalTime scale origin τ)) (center τ)) J τ)
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap)
      ((scale : ℝ)⁻¹ ^ 2 • ((fderiv ℝ
        (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin τ)))
        (center τ)).comp (F τ).toContinuousLinearMap)) J τ)
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (y : Space) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let z : Spacetime := (y, τ)
    let W := affineOneForm clock center B u
    let P := affinePressure clock center B p
    let V : Velocity := fun q => χ q.1 • W q
    let Q : Pressure := fun q => χ q.1 * P q
    let e := F τ
    let a : ℝ := scale
    let U := periodicLowFrequencyVelocity M (fun x => u (x, clock τ))
    let A := fderiv ℝ U (center τ)
    let L := spatialTranspose (a⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)))
    let low := parabolicAffineRemainderDrift a e U (center τ)
    let high := u (affineSpacetime clock center B z) - U (affineSpacetime clock center B z).1
    HasDerivWithinAt (fun s => V (y, s))
      (L (V z) + ν • affineDiffusion e V z - a⁻¹ ^ 2 • spatialPressureGradient Q z -
        spatialFDeriv V z (χ y • low y) -
        χ y • spatialFDeriv W z (a⁻¹ • e.symm high) +
        affineLowFrequencyCutoffResidual e ν (a⁻¹ ^ 2) χ W P low z) J τ := by
  intro clock B z W P V Q e a U A L low high
  have h := hu.parabolicOneForm_fixedScale_lowFrequency_transport scale F center hτ hclockMap hcenter hF y
  have hV := h.const_smul (χ y)
  have ht := hclockMap hτ
  have hpos : ContDiff ℝ ∞ (fun x : Space => B τ x + center τ) :=
    (B τ).contDiff.add contDiff_const
  have hW : ContDiff ℝ ∞ (fun x => W (x, τ)) :=
    (spatialTranspose (B τ).toContinuousLinearMap).contDiff.comp
      ((smooth_space_slice hu.velocitySmooth ht).comp hpos)
  have hP : ContDiff ℝ ∞ (fun x => P (x, τ)) :=
    (smooth_space_slice hu.pressureSmooth ht).comp hpos
  have hχ' : DifferentiableAt ℝ χ y := (hχ.differentiable (by simp)) y
  have hW' : DifferentiableAt ℝ (fun x => W (x, τ)) y := (hW.differentiable (by simp)) y
  have hP' : DifferentiableAt ℝ (fun x => P (x, τ)) y := (hP.differentiable (by simp)) y
  have hpressure : spatialPressureGradient Q z =
      χ y • spatialPressureGradient P z + P z • (fun i => fderiv ℝ χ y (basis i)) :=
    spatialPressureGradient_cutoff hχ' hP'
  have hdiffusion : affineDiffusion e V z =
      χ y • affineDiffusion e W z + affineDiffusionCutoffError e χ W z :=
    affineDiffusion_cutoff e z hχ hW
  have htransport (v : Space) :
      spatialFDeriv V z v = χ y • spatialFDeriv W z v + fderiv ℝ χ y v • W z :=
    spatialFDeriv_cutoff hχ' hW' v
  have hsource : parabolicAffineLowSource a e A
      (spatialAffineRemainder U (center τ) (B τ y)) W z =
      L (W z) - spatialFDeriv W z (low y) := by
    change _ = L (W z) - spatialFDeriv W z
      (a⁻¹ • e.symm (spatialAffineRemainder U (center τ) (a⁻¹ • e y)))
    rw [parabolicFrame_apply]
    rfl
  have hLV : L (V z) = χ y • L (W z) := by
    change L (χ y • W z) = _
    rw [map_smul]
  change HasDerivWithinAt (fun s => V (y, s))
    (χ y • (ν • affineDiffusion e W z - a⁻¹ ^ 2 • spatialPressureGradient P z -
      spatialFDeriv W z (a⁻¹ • e.symm high) +
      parabolicAffineLowSource a e A (spatialAffineRemainder U (center τ) (B τ y)) W z)) J τ at hV
  rw [hsource] at hV
  convert hV using 1
  rw [hLV, hdiffusion, hpressure, htransport]
  unfold affineLowFrequencyCutoffResidual
  dsimp only
  rw [htransport]
  simp only [map_sub, map_smul, smul_eq_mul, smul_sub, smul_add, smul_smul]
  module

end NavierStokes
