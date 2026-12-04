import AffineCutoff

/-!
# Momentum of the spatially localized one-form

The cutoff field uses its own raised velocity for convection. The
remainder records the exterior transport, diffusion commutator, and
pressure cutoff term. Its divergence defect is given separately by the
cutoff divergence identity.
-/

open Filter Set
open scoped ContDiff Topology

namespace NavierStokes

noncomputable def affineCutoffRemainder (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (drift : Space)
    (χ : Space → ℝ) (W : Velocity) (P : Pressure) (z : Spacetime) : Space :=
  let v := affineSharp e (W z)
  let V : Velocity := fun q => χ q.1 • W q
  fderiv ℝ χ z.1 (v - drift) • W z -
    ν • affineDiffusionCutoffError e χ W z +
    (σ * P z) • (fun i => fderiv ℝ χ z.1 (basis i)) -
    (1 - χ z.1) • spatialFDeriv V z v

theorem affineCutoffRemainder_zero_of_const_derivatives {χ : Space → ℝ} {W : Velocity} {P : Pressure}
    (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (drift : Space) (z : Spacetime)
    (hχ : DifferentiableAt ℝ χ z.1)
    (hW : DifferentiableAt ℝ (fun y => W (y, z.2)) z.1)
    (hval : χ z.1 = 0 ∨ χ z.1 = 1)
    (hfirst : fderiv ℝ χ z.1 = 0) (hsecond : metricCutoffLaplacian e χ z.1 = 0) :
    affineCutoffRemainder e ν σ drift χ W P z = 0 := by
  dsimp only [affineCutoffRemainder]
  rw [spatialFDeriv_cutoff hχ hW]
  have hgrad : (fun i => fderiv ℝ χ z.1 (basis i)) = (0 : Space) := by
    ext i
    simp [hfirst]
  rw [hgrad]
  rcases hval with hval | hval <;>
    simp [affineDiffusionCutoffError, hfirst, hsecond, hval]

/-- A locally constant cutoff has no residual in the interior or exterior plateau. -/
theorem affineCutoffRemainder_zero_of_locally_constant {χ : Space → ℝ} {W : Velocity} {P : Pressure}
    (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (drift : Space) (z : Spacetime)
    (hW : DifferentiableAt ℝ (fun y => W (y, z.2)) z.1)
    {c : ℝ} (hc : c = 0 ∨ c = 1) (hconst : χ =ᶠ[𝓝 z.1] fun _ => c) :
    affineCutoffRemainder e ν σ drift χ W P z = 0 := by
  have hχ : DifferentiableAt ℝ χ z.1 :=
    ((hasFDerivAt_const (x := z.1) (c := c)).congr_of_eventuallyEq hconst).differentiableAt
  have hfirst : fderiv ℝ χ z.1 = 0 :=
    (hconst.fderiv_eq (𝕜 := ℝ)).trans (hasFDerivAt_const (x := z.1) (c := c)).fderiv
  have hnear : ∀ᶠ x in 𝓝 z.1, fderiv ℝ χ x = 0 :=
    (hconst.fderiv (𝕜 := ℝ)).mono fun x hx =>
      hx.trans (hasFDerivAt_const (x := x) (c := c)).fderiv
  have hsecond : metricCutoffLaplacian e χ z.1 = 0 := by
    unfold metricCutoffLaplacian
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdir : (fun x => (fderiv ℝ χ x) (e.symm (basis i))) =ᶠ[𝓝 z.1] fun _ => (0 : ℝ) :=
      hnear.mono fun x hx => by simp [hx]
    rw [hdir.fderiv_eq (𝕜 := ℝ), (hasFDerivAt_const (x := z.1) (c := (0 : ℝ))).fderiv,
      ContinuousLinearMap.zero_apply]
  have hval : χ z.1 = 0 ∨ χ z.1 = 1 := hconst.eq_of_nhds.symm ▸ hc
  exact affineCutoffRemainder_zero_of_const_derivatives e ν σ drift z hχ hW
    hval hfirst hsecond

theorem affineCutoffRemainder_scaledCutoff_zero_off_shell {χ : Space → ℝ} {W : Velocity}
    {P : Pressure} (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (drift : Space) (z : Spacetime)
    {R : ℝ} (hR : 0 < R)
    (hW : DifferentiableAt ℝ (fun y => W (y, z.2)) z.1)
    (hin : ∀ x, ‖x‖ < 1 → χ x = 1) (hout : ∀ x, 2 < ‖x‖ → χ x = 0)
    (hz : ‖z.1‖ < R ∨ 2 * R < ‖z.1‖) :
    affineCutoffRemainder e ν σ drift (scaledCutoff R χ) W P z = 0 := by
  have hnorm (x : Space) : ‖R⁻¹ • x‖ = ‖x‖ / R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_mul_inv, mul_comm]
  rcases hz with hz | hz
  · apply affineCutoffRemainder_zero_of_locally_constant e ν σ drift z hW (c := 1) (Or.inr rfl)
    have hnear : ∀ᶠ x in 𝓝 z.1, ‖x‖ < R := (isOpen_lt continuous_norm continuous_const).mem_nhds hz
    exact hnear.mono fun x hx =>
      hin _ (by rw [hnorm, div_lt_iff₀ hR, one_mul]; exact hx)
  · apply affineCutoffRemainder_zero_of_locally_constant e ν σ drift z hW (c := 0) (Or.inl rfl)
    have hnear : ∀ᶠ x in 𝓝 z.1, 2 * R < ‖x‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hz
    exact hnear.mono fun x hx =>
      hout _ (by rw [hnorm, lt_div_iff₀ hR]; exact hx)

/-- Exact equation after a spatial cutoff at a fixed root scale.
    The pressure is cut before taking its gradient. -/
theorem SolvesOn.parabolicOneForm_fixedScale_cutoff_hasDerivWithinAt {T ν τ origin : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) {J : Set ℝ}
    (hτ : τ ∈ J) (hclockMap : MapsTo (physicalTime scale origin) J (Ico 0 T))
    {center' : Space} {F' : Space →L[ℝ] Space}
    (hcenter : HasDerivWithinAt center center' J τ)
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J τ)
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (y : Space) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let z : Spacetime := (y, τ)
    let W := affineOneForm clock center B u
    let P := affinePressure clock center B p
    let V : Velocity := fun q => χ q.1 • W q
    let Q : Pressure := fun q => χ q.1 * P q
    let e := F τ
    let drift := e.symm (F' y) + (scale : ℝ) • e.symm center'
    let σ := (scale : ℝ)⁻¹ ^ 2
    HasDerivWithinAt (fun s => V (y, s))
      (spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap (V z)) +
        spatialFDeriv V z (drift - affineSharp e (V z)) +
        ν • affineDiffusion e V z - σ • spatialPressureGradient Q z +
        affineCutoffRemainder e ν σ drift χ W P z) J τ := by
  intro clock B z W P V Q e drift σ
  let v := affineSharp e (W z)
  have h := hu.parabolicOneForm_fixedScale_hasDerivWithinAt scale F center hτ hclockMap hcenter hF y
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
  have htransport (q : Space) :
      spatialFDeriv V z q = χ y • spatialFDeriv W z q + fderiv ℝ χ y q • W z :=
    spatialFDeriv_cutoff hχ' hW' q
  have hstretch : spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap (V z)) =
      χ y • spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap (W z)) := by
    change spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap (χ y • W z)) = _
    rw [map_smul, map_smul]
  have hsharp : affineSharp e (V z) = χ y • v := map_smul (affineSharp e) (χ y) (W z)
  change HasDerivWithinAt (fun s => V (y, s))
    (χ y • (spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap (W z)) +
      spatialFDeriv W z drift + ν • affineDiffusion e W z -
      σ • spatialPressureGradient P z - spatialFDeriv W z v)) J τ at hV
  convert hV using 1
  rw [hstretch, hsharp, hdiffusion, hpressure]
  unfold affineCutoffRemainder
  change _ + (fderiv ℝ χ y (v - drift) • W z -
    ν • affineDiffusionCutoffError e χ W z + (σ * P z) • (fun i => fderiv ℝ χ y (basis i)) -
    (1 - χ y) • spatialFDeriv V z v) = _
  rw [htransport, htransport]
  simp only [map_sub, map_smul, smul_eq_mul, smul_sub, smul_add, smul_smul]
  module

end NavierStokes
