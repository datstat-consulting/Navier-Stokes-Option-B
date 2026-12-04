import PeriodicLowFrequencyAffine
import ParabolicAffineMomentum
import AffineTransportWork

/-!
# Low-frequency transport in the affine chart

The center and linear frame follow the value and derivative of the low
velocity. In the chart the corresponding translation and linear transport
cancel. The one-form stretching and the quadratic Taylor remainder enter
as separate terms in the resulting equation.
-/

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- The spatial Taylor remainder after subtracting the value and derivative
    at the chart center. -/
noncomputable def spatialAffineRemainder (f : Space → Space) (x h : Space) : Space :=
  f (x + h) - f x - fderiv ℝ f x h

/-- The Taylor remainder retains the divergence constraint. -/
theorem spatialDivergence_spatialAffineRemainder {f : Space → Space} (hf : Differentiable ℝ f)
    (hdiv : ∀ x, spatialDivergence f x = 0) (x y : Space) :
    spatialDivergence (spatialAffineRemainder f x) y = 0 := by
  have hd : HasFDerivAt (spatialAffineRemainder f x) (fderiv ℝ f (x + y) - fderiv ℝ f x) y :=
    (((hf (x + y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_add x)).sub_const (f x)).sub
      (fderiv ℝ f x).hasFDerivAt
  have h (i : Fin 3) : coordinateDerivative i (fun z => spatialAffineRemainder f x z i) y =
      coordinateDerivative i (fun z => f z i) (x + y) - coordinateDerivative i (fun z => f z i) x := by
    let π := (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)
    have h₀ : HasFDerivAt (fun z => spatialAffineRemainder f x z i)
        (π.comp (fderiv ℝ f (x + y) - fderiv ℝ f x)) y := π.hasFDerivAt.comp y hd
    have h₁ : HasFDerivAt (fun z => f z i) (π.comp (fderiv ℝ f (x + y))) (x + y) :=
      π.hasFDerivAt.comp (x + y) (hf _).hasFDerivAt
    have h₂ : HasFDerivAt (fun z => f z i) (π.comp (fderiv ℝ f x)) x :=
      π.hasFDerivAt.comp x (hf x).hasFDerivAt
    unfold coordinateDerivative
    rw [h₀.fderiv, h₁.fderiv, h₂.fderiv]
    rfl
  unfold spatialDivergence at *
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, hdiv, hdiv, sub_zero]

/-- The contravariant Taylor-remainder drift in the chart. -/
noncomputable def parabolicAffineRemainderDrift (a : ℝ) (e : Space ≃L[ℝ] Space)
    (U : Space → Space) (x y : Space) : Space :=
  a⁻¹ • e.symm (spatialAffineRemainder U x (a⁻¹ • e y))

theorem contDiff_parabolicAffineRemainderDrift (a : ℝ) (e : Space ≃L[ℝ] Space)
    {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    ContDiff ℝ 1 (parabolicAffineRemainderDrift a e U x) := by
  have hr : ContDiff ℝ 1 (spatialAffineRemainder U x) :=
    ((hU.comp (show ContDiff ℝ 1 (fun y : Space => x + y) from contDiff_const.add contDiff_id)).sub
      contDiff_const).sub (fderiv ℝ U x).contDiff
  exact (e.symm.contDiff.comp (hr.comp (e.contDiff.const_smul a⁻¹))).const_smul a⁻¹

theorem spatialDivergence_parabolicAffineRemainderDrift (scale : ℝˣ) (e : Space ≃L[ℝ] Space)
    {U : Space → Space} (hU : Differentiable ℝ U) (hdiv : ∀ y, spatialDivergence U y = 0) (x y : Space) :
    spatialDivergence (parabolicAffineRemainderDrift scale e U x) y = 0 := by
  let B := parabolicFrame (fun _ : ℝ => scale) (fun _ => e) 0
  let r := spatialAffineRemainder U x
  have hr : Differentiable ℝ r := by
    unfold r spatialAffineRemainder
    exact ((hU.comp (differentiable_id.const_add x)).sub_const _).sub
      (fderiv ℝ U x).differentiable
  let v (z : Space) := B.symm (r (B z + 0))
  have hv : Differentiable ℝ v := B.symm.differentiable.comp
    (hr.comp (B.differentiable.add_const 0))
  have hV : parabolicAffineRemainderDrift scale e U x = fun z => (scale : ℝ)⁻¹ ^ 2 • v z := by
    funext z
    change _ = (scale : ℝ)⁻¹ ^ 2 • B.symm (r (B z + 0))
    rw [add_zero, show B z = (scale : ℝ)⁻¹ • e z from parabolicFrame_apply _ _ _ _,
      show B.symm _ = (scale : ℝ) • e.symm _ from parabolicFrame_symm_apply _ _ _ _, smul_smul]
    have hs := scale.ne_zero
    have he : (scale : ℝ)⁻¹ ^ 2 * (scale : ℝ) = (scale : ℝ)⁻¹ := by field_simp [hs]
    rw [he]
    rfl
  have hd := spatialDivergence_affine_vector hr B 0 y
  change spatialDivergence v y = spatialDivergence r (B y + 0) at hd
  rw [spatialDivergence_spatialAffineRemainder hU hdiv] at hd
  have hpart (i : Fin 3) :
      coordinateDerivative i (fun z => ((scale : ℝ)⁻¹ ^ 2 • v z) i) y =
        (scale : ℝ)⁻¹ ^ 2 * coordinateDerivative i (fun z => v z i) y := by
    have hvi : DifferentiableAt ℝ (fun z => v z i) y :=
      (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).differentiableAt.comp y (hv y)
    change fderiv ℝ (fun z => (scale : ℝ)⁻¹ ^ 2 * v z i) y (basis i) = _
    rw [fderiv_const_mul hvi]
    rfl
  rw [hV]
  unfold spatialDivergence at hd ⊢
  rw [Finset.sum_congr rfl (fun i _ => hpart i), ← Finset.mul_sum, hd, mul_zero]

/-- The low-frequency part of the momentum source in a transported chart.
    The strain acts on the one-form, and the Taylor remainder on transport. -/
noncomputable def parabolicAffineLowSource (a : ℝ) (e : Space ≃L[ℝ] Space)
    (A : Space →L[ℝ] Space) (r : Space) (W : Velocity) (z : Spacetime) : Space :=
  spatialTranspose (a⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap))) (W z) -
    spatialFDeriv W z (a⁻¹ • e.symm r)

set_option maxHeartbeats 950000 in
/-- The low translation and affine transport cancel in the fixed-scale
    one-form equation when the chart follows the low velocity. -/
theorem SolvesOn.parabolicOneForm_fixedScale_lowFrequency_transport {T ν τ origin M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) {J : Set ℝ}
    (hτ : τ ∈ J) (hclockMap : MapsTo (physicalTime scale origin) J (Ico 0 T))
    (hcenter : HasDerivWithinAt center
      ((scale : ℝ)⁻¹ ^ 2 • periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin τ)) (center τ)) J τ)
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap)
      ((scale : ℝ)⁻¹ ^ 2 • ((fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin τ)))
        (center τ)).comp (F τ).toContinuousLinearMap)) J τ)
    (y : Space) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let z : Spacetime := (y, τ)
    let W := affineOneForm clock center B u
    let P := affinePressure clock center B p
    let e := F τ
    let a : ℝ := scale
    let U := periodicLowFrequencyVelocity M (fun x => u (x, clock τ))
    let A := fderiv ℝ U (center τ)
    let x := affineSpacetime clock center B z
    let r := spatialAffineRemainder U (center τ) (B τ y)
    let high := u x - U x.1
    HasDerivWithinAt (fun s => W (y, s))
      (ν • affineDiffusion e W z - a⁻¹ ^ 2 • spatialPressureGradient P z -
        spatialFDeriv W z (a⁻¹ • e.symm high) + parabolicAffineLowSource a e A r W z) J τ := by
  intro clock B z W P e a U A x r high
  let c' := a⁻¹ ^ 2 • U (center τ)
  let F' := a⁻¹ ^ 2 • A.comp e.toContinuousLinearMap
  let σ := a⁻¹ ^ 2
  have ha : a ≠ 0 := scale.ne_zero
  have hσ : a * σ = a⁻¹ := by dsimp only [σ]; field_simp [ha]
  have hx : x.1 = a⁻¹ • e y + center τ := by
    change B τ y + center τ = _
    rw [parabolicFrame_apply]
  have hB : B τ y = a⁻¹ • e y := parabolicFrame_apply _ _ _ _
  have hsharp : affineSharp e (W z) = a⁻¹ • e.symm (u x) := by
    have hframe : (B τ).toContinuousLinearMap = a⁻¹ • e.toContinuousLinearMap :=
      parabolicFrame_toCLM _ _ _
    change affineSharp e (spatialTranspose (B τ).toContinuousLinearMap (u x)) = _
    rw [hframe, map_smul, ContinuousLinearMap.smul_apply, map_smul, affineSharp_spatialTranspose]
  have hstretch : spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap (W z)) =
      spatialTranspose (σ • (e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap))) (W z) := by
    rw [← ContinuousLinearMap.comp_smul]
    change _ = spatialTranspose (e.symm.toContinuousLinearMap.comp F') (W z)
    rw [spatialTranspose_comp, ContinuousLinearMap.comp_apply]
  have hdrift : e.symm (F' y) + a • e.symm c' = a⁻¹ • e.symm (U (center τ) + A (B τ y)) := by
    rw [hB]
    simp only [F', c', ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      map_add, map_smul, smul_add, smul_smul]
    change σ • e.symm (A (e y)) + (a * σ) • e.symm (U (center τ)) =
      a⁻¹ • e.symm (U (center τ)) + (a⁻¹ * a⁻¹) • e.symm (A (e y))
    rw [hσ, ← sq, add_comm]
  have hV : (U (center τ) + A (B τ y)) - u x = -(high + r) := by
    have hx' : x.1 = center τ + B τ y := by rw [hx, hB, add_comm]
    dsimp only [high, r, spatialAffineRemainder]
    rw [hx']
    abel
  have htransport : spatialFDeriv W z (e.symm (F' y) + a • e.symm c') -
      spatialFDeriv W z (affineSharp e (W z)) =
      -(spatialFDeriv W z (a⁻¹ • e.symm high) + spatialFDeriv W z (a⁻¹ • e.symm r)) := by
    rw [hdrift, hsharp, ← map_sub, ← smul_sub, ← map_sub, hV, map_neg, smul_neg, map_neg,
      map_add, smul_add, map_add]
  have h := hu.parabolicOneForm_fixedScale_hasDerivWithinAt scale F center hτ hclockMap hcenter hF y
  change HasDerivWithinAt (fun s => W (y, s))
    (spatialTranspose F' (spatialTranspose e.symm.toContinuousLinearMap (W z)) +
      spatialFDeriv W z (e.symm (F' y) + a • e.symm c') + ν • affineDiffusion e W z -
      σ • spatialPressureGradient P z - spatialFDeriv W z (affineSharp e (W z))) J τ at h
  convert h using 1
  rw [hstretch]
  unfold parabolicAffineLowSource
  linear_combination -htransport

/-- Moving the low-frequency strain and remainder transport onto the
    test gives a velocity pairing on the same chart core. -/
noncomputable def parabolicAffineLowAdjoint (a : ℝ) (e : Space ≃L[ℝ] Space)
    (U : Space → Space) (x : Space) (Ψ : Space → Space) (y : Space) : Space :=
  let L := a⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp ((fderiv ℝ U x).comp e.toContinuousLinearMap))
  L (Ψ y) + fderiv ℝ Ψ y (parabolicAffineRemainderDrift a e U x y)

theorem continuous_parabolicAffineLowAdjoint (a : ℝ) (e : Space ≃L[ℝ] Space)
    {U Ψ : Space → Space} (hU : ContDiff ℝ 1 U) (hΨ : ContDiff ℝ 1 Ψ) (x : Space) :
    Continuous (parabolicAffineLowAdjoint a e U x Ψ) := by
  unfold parabolicAffineLowAdjoint
  exact (ContinuousLinearMap.continuous _ |>.comp hΨ.continuous).add
    ((hΨ.continuous_fderiv one_ne_zero).clm_apply (contDiff_parabolicAffineRemainderDrift a e hU x).continuous)

theorem tsupport_parabolicAffineLowAdjoint_subset (a : ℝ) (e : Space ≃L[ℝ] Space)
    (U : Space → Space) (x : Space) (Ψ : Space → Space) :
    tsupport (parabolicAffineLowAdjoint a e U x Ψ) ⊆ tsupport Ψ := by
  apply closure_minimal _ (isClosed_tsupport Ψ)
  intro y hy
  by_contra h
  exact hy (by simp [parabolicAffineLowAdjoint, image_eq_zero_of_notMem_tsupport h,
    fderiv_of_notMem_tsupport ℝ h])

set_option maxHeartbeats 650000 in
/-- The low-frequency source transposes exactly to a compact velocity
    test. The remainder drift has zero divergence. -/
theorem integral_parabolicAffineLowSource_eq_adjoint (scale : ℝˣ) (e : Space ≃L[ℝ] Space)
    {U Ψ : Space → Space} (hU : ContDiff ℝ 1 U) (hdiv : ∀ x, spatialDivergence U x = 0)
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (x : Space) (W : Velocity) (τ : ℝ) (hW : ContDiff ℝ 1 (fun y => W (y, τ))) :
    (∫ y, dotVelocity (Ψ y) (parabolicAffineLowSource scale e (fderiv ℝ U x)
      (spatialAffineRemainder U x ((scale : ℝ)⁻¹ • e y)) W (y, τ))) =
      ∫ y, dotVelocity (parabolicAffineLowAdjoint scale e U x Ψ y) (W (y, τ)) := by
  let a : ℝ := scale
  let L := a⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp ((fderiv ℝ U x).comp e.toContinuousLinearMap))
  let v := parabolicAffineRemainderDrift a e U x
  let w (y : Space) := W (y, τ)
  let d (y : Space) := fderiv ℝ Ψ y (v y)
  have hv : ContDiff ℝ 1 v := contDiff_parabolicAffineRemainderDrift a e hU x
  have hd : Continuous d := (hΨ.continuous_fderiv one_ne_zero).clm_apply hv.continuous
  have hdc : HasCompactSupport d := hΨc.mono' fun y hy => by
    by_contra hyΨ
    exact hy (by simp [d, fderiv_of_notMem_tsupport ℝ hyΨ])
  have hL : Integrable (fun y => dotVelocity (L (Ψ y)) (w y)) :=
    integrable_dotVelocity_of_hasCompactSupport_left (L.continuous.comp hΨ.continuous) hW.continuous (hΨc.comp_left (map_zero L))
  have hD : Integrable (fun y => dotVelocity (d y) (w y)) :=
    integrable_dotVelocity_of_hasCompactSupport_left hd hW.continuous hdc
  have hAdv : Integrable (fun y => dotVelocity (Ψ y) (fderiv ℝ w y (v y))) :=
    integrable_dotVelocity_of_hasCompactSupport_left hΨ.continuous
      ((hW.continuous_fderiv one_ne_zero).clm_apply hv.continuous) hΨc
  have hsource (y : Space) : dotVelocity (Ψ y) (parabolicAffineLowSource a e (fderiv ℝ U x)
      (spatialAffineRemainder U x (a⁻¹ • e y)) W (y, τ)) =
        dotVelocity (L (Ψ y)) (w y) - dotVelocity (Ψ y) (fderiv ℝ w y (v y)) := by
    have hsub (b c : Space) : dotVelocity (Ψ y) (b - c) = dotVelocity (Ψ y) b - dotVelocity (Ψ y) c := by
      simp only [dotVelocity, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hcomm (b c : Space) : dotVelocity b c = dotVelocity c b := by simp [dotVelocity, mul_comm]
    unfold parabolicAffineLowSource
    rw [hsub, hcomm (Ψ y), dotVelocity_spatialTranspose, hcomm (W (y, τ))]
    rfl
  have htest (y : Space) :
      dotVelocity (parabolicAffineLowAdjoint a e U x Ψ y) (W (y, τ)) =
        dotVelocity (L (Ψ y)) (w y) + dotVelocity (d y) (w y) := by
    simp only [parabolicAffineLowAdjoint, dotVelocity, Pi.add_apply, add_mul, Finset.sum_add_distrib, L, d, v, w]
  calc
    _ = ∫ y, (dotVelocity (L (Ψ y)) (w y) - dotVelocity (Ψ y) (fderiv ℝ w y (v y))) :=
      integral_congr_ae (Filter.Eventually.of_forall hsource)
    _ = ∫ y, (dotVelocity (L (Ψ y)) (w y) + dotVelocity (d y) (w y)) := by
      rw [integral_sub hL hAdv,
        integral_dotVelocity_transport_eq_neg_of_divergence_zero (W := w) hW hΨ hv hΨc
          (spatialDivergence_parabolicAffineRemainderDrift scale e (hU.differentiable one_ne_zero) hdiv x),
        sub_neg_eq_add, integral_add hL hD]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y => (htest y).symm)

set_option maxHeartbeats 470000 in
/-- The adjoint test costs one derivative of the receiver and the low
    strain and remainder bounds on its support. -/
theorem norm_parabolicAffineLowAdjoint_le (scale : ℝˣ) (e : Space ≃L[ℝ] Space)
    {ε : ℝ} (hscale : 0 < (scale : ℝ)) (U : Space → Space) (x : Space) (Ψ : Space → Space)
    (hA : ‖fderiv ℝ U x‖ ≤ ε * (scale : ℝ) ^ 2)
    (hr : ∀ y ∈ tsupport Ψ, ‖spatialAffineRemainder U x ((scale : ℝ)⁻¹ • e y)‖ ≤ ε * (scale : ℝ))
    (y : Space) :
    ‖parabolicAffineLowAdjoint scale e U x Ψ y‖ ≤ (ε * ‖e.symm.toContinuousLinearMap‖) *
      (‖e.toContinuousLinearMap‖ * ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖) := by
  let a : ℝ := scale
  let A := fderiv ℝ U x
  let L := a⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap))
  let v := parabolicAffineRemainderDrift a e U x
  have hL : ‖L‖ ≤ ε * ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ := by
    calc
      _ ≤ a⁻¹ ^ 2 * (‖e.symm.toContinuousLinearMap‖ * (‖A‖ * ‖e.toContinuousLinearMap‖)) := by
        dsimp only [L]
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg (a⁻¹))]
        gcongr
        exact (e.symm.toContinuousLinearMap.opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (A.opNorm_comp_le _) (norm_nonneg _))
      _ ≤ a⁻¹ ^ 2 * (‖e.symm.toContinuousLinearMap‖ * ((ε * a ^ 2) * ‖e.toContinuousLinearMap‖)) := by gcongr
      _ = _ := by field_simp [show a ≠ 0 from scale.ne_zero]
  by_cases hy : y ∈ tsupport Ψ
  · have hv : ‖v y‖ ≤ ε * ‖e.symm.toContinuousLinearMap‖ := by
      calc
        _ ≤ a⁻¹ * (‖e.symm.toContinuousLinearMap‖ * (ε * a)) := by
          dsimp only [v, parabolicAffineRemainderDrift]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hscale.le)
          exact (e.symm.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hr y hy) (norm_nonneg _))
        _ = _ := by field_simp [show a ≠ 0 from scale.ne_zero]
    change ‖L (Ψ y) + fderiv ℝ Ψ y (v y)‖ ≤ _
    calc
      _ ≤ ‖L (Ψ y)‖ + ‖fderiv ℝ Ψ y (v y)‖ := norm_add_le _ _
      _ ≤ (ε * ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖) * ‖Ψ y‖ +
          ‖fderiv ℝ Ψ y‖ * (ε * ‖e.symm.toContinuousLinearMap‖) :=
        add_le_add ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
          (((fderiv ℝ Ψ y).le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
      _ = _ := by ring
  · simp [parabolicAffineLowAdjoint, image_eq_zero_of_notMem_tsupport hy,
      fderiv_of_notMem_tsupport ℝ hy]

set_option maxHeartbeats 1200000 in
/-- The signed low-frequency work only differentiates the compactly
    supported test after integrating the remainder drift by parts. -/
theorem abs_integral_parabolicAffineLowSource_le (scale : ℝˣ) (e : Space ≃L[ℝ] Space)
    {ε : ℝ} (hscale : 0 < (scale : ℝ))
    {U Ψ : Space → Space} (hU : ContDiff ℝ 1 U) (hdiv : ∀ x, spatialDivergence U x = 0)
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (x : Space) (W : Velocity) (τ : ℝ) (hW : ContDiff ℝ 1 (fun y => W (y, τ)))
    (hA : ‖fderiv ℝ U x‖ ≤ ε * (scale : ℝ) ^ 2)
    (hr : ∀ y ∈ tsupport Ψ, ‖spatialAffineRemainder U x ((scale : ℝ)⁻¹ • e y)‖ ≤ ε * (scale : ℝ)) :
    |∫ y, dotVelocity (Ψ y) (parabolicAffineLowSource scale e (fderiv ℝ U x)
      (spatialAffineRemainder U x ((scale : ℝ)⁻¹ • e y)) W (y, τ))| ≤
      (3 * ε * ‖e.symm.toContinuousLinearMap‖) * ∫ y, ‖W (y, τ)‖ *
        (‖e.toContinuousLinearMap‖ * ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖) := by
  let Φ := parabolicAffineLowAdjoint scale e U x Ψ
  let g (y : Space) := ‖W (y, τ)‖ * (‖e.toContinuousLinearMap‖ * ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖)
  have hΦc : HasCompactSupport Φ := hΨc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_parabolicAffineLowAdjoint_subset scale e U x Ψ)
  have hI : Integrable (fun y => dotVelocity (Φ y) (W (y, τ))) :=
    integrable_dotVelocity_of_hasCompactSupport_left (continuous_parabolicAffineLowAdjoint scale e hU hΨ x)
      hW.continuous hΦc
  have hIg : Integrable g := by
    have hgc : Continuous g := hW.continuous.norm.mul
      ((continuous_const.mul hΨ.continuous.norm).add (hΨ.continuous_fderiv one_ne_zero).norm)
    have hΨn : HasCompactSupport (fun y => ‖Ψ y‖) := hΨc.comp_left norm_zero
    have hΨD : HasCompactSupport (fun y => ‖fderiv ℝ Ψ y‖) := (hΨc.fderiv (𝕜 := ℝ)).comp_left norm_zero
    exact hgc.integrable_of_hasCompactSupport ((hΨn.mul_left.add hΨD).mul_left)
  rw [integral_parabolicAffineLowSource_eq_adjoint scale e hU hdiv hΨ hΨc x W τ hW, ← Real.norm_eq_abs]
  change ‖∫ y, dotVelocity (Φ y) (W (y, τ))‖ ≤ _
  calc
    _ ≤ ∫ y, ‖dotVelocity (Φ y) (W (y, τ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (3 * ε * ‖e.symm.toContinuousLinearMap‖) * g y := by
      apply integral_mono hI.norm (hIg.const_mul _)
      intro y
      have h := norm_parabolicAffineLowAdjoint_le scale e hscale U x Ψ hA hr y
      change ‖dotVelocity (Φ y) (W (y, τ))‖ ≤ (3 * ε * ‖e.symm.toContinuousLinearMap‖) * g y
      rw [Real.norm_eq_abs]
      refine (abs_dotVelocity_le _ _).trans ?_
      calc
        _ ≤ 3 * (((ε * ‖e.symm.toContinuousLinearMap‖) *
            (‖e.toContinuousLinearMap‖ * ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖)) * ‖W (y, τ)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (by norm_num)
        _ = _ := by dsimp only [g]; ring
    _ = _ := integral_const_mul _ _

set_option maxHeartbeats 700000 in
/-- At the recurrent cutoff the physical low-frequency work is small on
    every chart core, with the derivative placed on the test. The scale
    threshold also gives the high-frequency reset bound. -/
theorem SolvesOn.exists_recurrent_affineLowWork_bound {T ν t₀ θ R ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ht₀ : t₀ ∈ Ico 0 T) (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun y => u (y, t₀)) M ≤ ε ∧
        ∀ t ∈ Ico 0 T, ∀ (e : Space ≃L[ℝ] Space) (x : Space) (Ψ : Space → Space),
          ContDiff ℝ 1 Ψ → HasCompactSupport Ψ → (∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) →
          let U := periodicLowFrequencyVelocity M (fun y => u (y, t))
          let W : Velocity := fun z => spatialTranspose (a⁻¹ • e.toContinuousLinearMap)
            (u (a⁻¹ • e z.1 + x, t))
          |∫ y, dotVelocity (Ψ y) (parabolicAffineLowSource a e (fderiv ℝ U x)
            (spatialAffineRemainder U x (a⁻¹ • e y)) W (y, 0))| ≤
            (3 * ε * ‖e.symm.toContinuousLinearMap‖) * ∫ y, ‖W (y, 0)‖ *
              (‖e.toContinuousLinearMap‖ * ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖) := by
  obtain ⟨Λ, hΛ, hcut⟩ := hu.exists_recurrent_lowFrequency_affine_reset_scale (R := R) hν ht₀ hθ₁ hθ₂ hε
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale a M
  have ha : 0 < a := zero_lt_one.trans_le (hΛ.trans hscale)
  obtain ⟨hreset, hlow⟩ := hcut a hscale
  refine ⟨hreset, ?_⟩
  intro t ht e x Ψ hΨ hc hcore U W
  have hU : ContDiff ℝ 1 U := by
    apply contDiff_pi.mpr
    intro j
    exact Complex.reCLM.contDiff.comp ((smooth_scalarPolynomial (annularCutoffModes M)
      (fun k => velocityFourierCoeff (fun y => u (y, t)) k j)).of_le (by simp))
  have hW : ContDiff ℝ 1 (fun y => W (y, 0)) :=
    (spatialTranspose (a⁻¹ • e.toContinuousLinearMap)).contDiff.comp
      (((smooth_space_slice hu.velocitySmooth ht).of_le (by simp)).comp
        ((e.contDiff.const_smul a⁻¹).add contDiff_const))
  obtain ⟨_, hA, hr⟩ := hlow t ht x
  apply abs_integral_parabolicAffineLowSource_le scale e ha hU
    (hu.periodicLowFrequencyVelocity_divergence_zero ht) hΨ hc x W 0 hW hA
  intro y hy
  have hdist : ‖(x + a⁻¹ • e y) - x‖ ≤ R / a := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), div_eq_mul_inv, mul_comm R]
    exact mul_le_mul_of_nonneg_left (hcore y hy) (inv_nonneg.mpr ha.le)
  simpa only [spatialAffineRemainder, add_sub_cancel_left] using hr (x + a⁻¹ • e y) hdist

end NavierStokes
