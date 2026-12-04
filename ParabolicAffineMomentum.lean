import AffineMomentum

/-!
# Parabolic normalization of the affine momentum equation

The affine spatial map is the frame divided by the scale. The inverse
clock runs at the reciprocal square of the scale. Consequently the
diffusion and transport terms have their normalized metric coefficients.
The logarithmic scale derivative supplies both dilation terms.
-/

open Set
open scoped ContDiff

namespace NavierStokes

private theorem units_smul_spatialMap (a : ℝˣ) (e : Space ≃L[ℝ] Space) :
    (a • e).toContinuousLinearMap = (a : ℝ) • e.toContinuousLinearMap := by
  ext x i
  exact congrFun (ContinuousLinearEquiv.smul_apply a e x) i

noncomputable def parabolicFrame (scale : ℝ → ℝˣ) (F : ℝ → Space ≃L[ℝ] Space)
    (s : ℝ) : Space ≃L[ℝ] Space := (scale s)⁻¹ • F s

theorem parabolicFrame_apply (scale : ℝ → ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (t : ℝ) (y : Space) :
    parabolicFrame scale F t y = (scale t : ℝ)⁻¹ • F t y := by
  rw [parabolicFrame, ContinuousLinearEquiv.smul_apply, Units.val_inv_eq_inv_val]

theorem parabolicFrame_symm_apply (scale : ℝ → ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (t : ℝ) (v : Space) :
    (parabolicFrame scale F t).symm v = (scale t : ℝ) • (F t).symm v := by
  rw [parabolicFrame, ContinuousLinearEquiv.symm_smul_apply, inv_inv]

theorem parabolicFrame_toCLM (scale : ℝ → ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (t : ℝ) :
    (parabolicFrame scale F t).toContinuousLinearMap = (scale t : ℝ)⁻¹ • (F t).toContinuousLinearMap := by
  rw [parabolicFrame, units_smul_spatialMap, Units.val_inv_eq_inv_val]

private theorem parabolicFrame_symm_toCLM (scale : ℝ → ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (t : ℝ) :
    (parabolicFrame scale F t).symm.toContinuousLinearMap = (scale t : ℝ) • (F t).symm.toContinuousLinearMap := by
  ext v i
  exact congrFun (parabolicFrame_symm_apply scale F t v) i

theorem parabolicOneForm_eq (scale : ℝ → ℝˣ) (F : ℝ → Space ≃L[ℝ] Space)
    (clock : ℝ → ℝ) (center : ℝ → Space) (u : Velocity) (z : Spacetime) :
    affineOneForm clock center (parabolicFrame scale F) u z =
      (scale z.2 : ℝ)⁻¹ • spatialTranspose (F z.2).toContinuousLinearMap
        (u ((scale z.2 : ℝ)⁻¹ • F z.2 z.1 + center z.2, clock z.2)) := by
  unfold affineOneForm affineSpacetime
  rw [parabolicFrame_apply, parabolicFrame_toCLM, map_smul, ContinuousLinearMap.smul_apply]

private theorem affineSharp_parabolicFrame (scale : ℝ → ℝˣ) (F : ℝ → Space ≃L[ℝ] Space)
    (t : ℝ) (w : Space) :
    affineSharp (parabolicFrame scale F t) w = (scale t : ℝ) ^ 2 • affineSharp (F t) w := by
  simp only [affineSharp, parabolicFrame_symm_toCLM, map_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply]
  rw [smul_smul, ← sq]

private theorem affineDiffusion_parabolicFrame (scale : ℝ → ℝˣ) (F : ℝ → Space ≃L[ℝ] Space)
    (w : Velocity) (z : Spacetime) (hw : ContDiff ℝ ∞ (fun y => w (y, z.2))) :
    affineDiffusion (parabolicFrame scale F z.2) w z =
      (scale z.2 : ℝ) ^ 2 • affineDiffusion (F z.2) w z := by
  let f (y : Space) := w (y, z.2)
  let a : ℝ := scale z.2
  simp only [affineDiffusion, parabolicFrame_symm_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let v := (F z.2).symm (basis i)
  change fderiv ℝ (fun x => fderiv ℝ f x (a • v)) z.1 (a • v) =
    a ^ 2 • fderiv ℝ (fun x => fderiv ℝ f x v) z.1 v
  have hf : ContDiff ℝ ∞ f := hw
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hv : ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) := hf'.clm_apply contDiff_const
  have hd : DifferentiableAt ℝ (fun x => fderiv ℝ f x v) z.1 := (hv.differentiable (by simp)) z.1
  have he : (fun x => fderiv ℝ f x (a • v)) = a • (fun x => fderiv ℝ f x v) :=
    funext fun x => map_smul (fderiv ℝ f x) a v
  rw [he, fderiv_const_smul hd, ContinuousLinearMap.smul_apply, map_smul, smul_smul, ← sq]

/-- For a clock with slope equal to the reciprocal square of the scale,
    the moving momentum equation has the two expected dilation terms.
    The pressure here is the pulled-back scalar physical pressure. -/
theorem SolvesOn.parabolicOneForm_hasDerivWithinAt {T ν τ scale' : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝ → ℝˣ) (F : ℝ → Space ≃L[ℝ] Space)
    (clock : ℝ → ℝ) (center : ℝ → Space) {J : Set ℝ}
    (hτ : τ ∈ J) (hclockMap : MapsTo clock J (Ico 0 T))
    {center' : Space} {F' : Space →L[ℝ] Space}
    (hclock : HasDerivWithinAt clock ((scale τ : ℝ)⁻¹ ^ 2) J τ)
    (hcenter : HasDerivWithinAt center center' J τ)
    (hscale : HasDerivWithinAt (fun s => (scale s : ℝ)) scale' J τ)
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J τ)
    (y : Space) :
    let z : Spacetime := (y, τ)
    let W := affineOneForm clock center (parabolicFrame scale F) u
    let P := affinePressure clock center (parabolicFrame scale F) p
    let e := F τ
    let a : ℝ := scale τ
    HasDerivWithinAt (fun s => W (y, s))
      (spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap (W z)) +
        spatialFDeriv W z (e.symm (F' y) + a • e.symm center') -
        (scale' / a) • (W z + spatialFDeriv W z y) +
        ν • affineDiffusion e W z - a⁻¹ ^ 2 • spatialPressureGradient P z -
        spatialFDeriv W z (affineSharp e (W z))) J τ := by
  intro z W P e a
  let B := parabolicFrame scale F
  let eB := B τ
  let B' : Space →L[ℝ] Space := a⁻¹ • F' + (-scale' / a ^ 2) • e.toContinuousLinearMap
  have ha : a ≠ 0 := (scale τ).ne_zero
  have hB : HasDerivWithinAt (fun s => (B s).toContinuousLinearMap) B' J τ := by
    have he : (fun s => (B s).toContinuousLinearMap) =
        (fun s => (scale s : ℝ)⁻¹ • (F s).toContinuousLinearMap) :=
      funext (parabolicFrame_toCLM scale F)
    rw [he]
    exact (hscale.inv ha).smul hF
  have h := hu.affineOneForm_hasDerivWithinAt clock center B hτ hclockMap hclock hcenter hB y
  have he (v : Space) : eB.symm v = a • e.symm v :=
    parabolicFrame_symm_apply scale F τ v
  have heinverse : eB.symm.toContinuousLinearMap = a • e.symm.toContinuousLinearMap :=
    parabolicFrame_symm_toCLM scale F τ
  have ha₁ : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have ha₂ : a⁻¹ ^ 2 * a ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha, one_pow]
  have hscaleDiv : a * (-scale' / a ^ 2) = -(scale' / a) := by
    field_simp [ha]
  have hDrift : eB.symm (B' y + center') =
      e.symm (F' y) + a • e.symm center' - (scale' / a) • y := by
    rw [he]
    simp only [B', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      map_add, map_smul, show e.symm (e.toContinuousLinearMap y) = y from e.symm_apply_apply y,
      smul_add, smul_smul, ha₁, hscaleDiv, one_smul, neg_smul]
    abel
  have hStretch : spatialTranspose B' (spatialTranspose eB.symm.toContinuousLinearMap (W z)) =
      spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap (W z)) -
        (scale' / a) • W z := by
    have hTw := spatialTranspose_symm_apply e.symm (W z)
    simp only [ContinuousLinearEquiv.symm_symm] at hTw
    simp only [heinverse, B', map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_add, smul_smul, ha₁, hscaleDiv, one_smul, neg_smul, hTw]
    abel
  have hw : ContDiff ℝ ∞ (fun x => W (x, τ)) := by
    have hpos : ContDiff ℝ ∞ (fun x : Space => eB x + center τ) :=
      eB.contDiff.add contDiff_const
    exact (spatialTranspose eB.toContinuousLinearMap).contDiff.comp
      ((smooth_space_slice hu.velocitySmooth (hclockMap hτ)).comp hpos)
  have hDiff : affineDiffusion eB W z = a ^ 2 • affineDiffusion e W z :=
    affineDiffusion_parabolicFrame scale F W z hw
  have hSharp : affineSharp eB (W z) = a ^ 2 • affineSharp e (W z) :=
    affineSharp_parabolicFrame scale F τ (W z)
  change HasDerivWithinAt (fun s => W (y, s))
    (spatialTranspose B' (spatialTranspose eB.symm.toContinuousLinearMap (W z)) +
      spatialFDeriv W z (eB.symm (B' y + center')) +
      a⁻¹ ^ 2 • (ν • affineDiffusion eB W z - spatialPressureGradient P z -
        spatialFDeriv W z (affineSharp eB (W z)))) J τ at h
  convert h using 1
  rw [hStretch, hDrift, hDiff, hSharp]
  simp only [map_sub, map_smul, smul_sub, smul_add, smul_smul,
    mul_left_comm (a⁻¹ ^ 2) ν, ha₂, mul_one, one_smul]
  module

theorem physicalTime_hasDerivAt (scale origin τ : ℝ) :
    HasDerivAt (physicalTime scale origin) (scale⁻¹ ^ 2) τ := by
  simpa only [physicalTime, id_eq, mul_one] using
    (((hasDerivAt_id τ).const_mul (scale⁻¹ ^ 2)).add_const origin)

/-- Momentum on the constant-scale clock used at an individual root. -/
theorem SolvesOn.parabolicOneForm_fixedScale_hasDerivWithinAt {T ν τ origin : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) {J : Set ℝ}
    (hτ : τ ∈ J) (hclockMap : MapsTo (physicalTime scale origin) J (Ico 0 T))
    {center' : Space} {F' : Space →L[ℝ] Space}
    (hcenter : HasDerivWithinAt center center' J τ)
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J τ)
    (y : Space) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let z : Spacetime := (y, τ)
    let W := affineOneForm clock center B u
    let P := affinePressure clock center B p
    let e := F τ
    HasDerivWithinAt (fun s => W (y, s))
      (spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap (W z)) +
        spatialFDeriv W z (e.symm (F' y) + (scale : ℝ) • e.symm center') +
        ν • affineDiffusion e W z - (scale : ℝ)⁻¹ ^ 2 • spatialPressureGradient P z -
        spatialFDeriv W z (affineSharp e (W z))) J τ := by
  simpa only [zero_div, zero_smul, sub_zero] using
    hu.parabolicOneForm_hasDerivWithinAt (fun _ => scale) F (physicalTime scale origin) center
      hτ hclockMap (physicalTime_hasDerivAt (scale : ℝ) origin τ).hasDerivWithinAt hcenter
      (hasDerivWithinAt_const τ J (scale : ℝ)) hF y

end NavierStokes
