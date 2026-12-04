import PeriodicRecordedAffineAnnularDiffusion
import PeriodicRecordedAffineAnnularConvection
import PeriodicAffineLowCutoffMomentum
import PeriodicAffineHighSourceShell

open Set
open scoped ContDiff

namespace NavierStokes

/-- The cutoff product rule keeps the diffusion, pressure, and drift
    corrections with the actual cutoff field. -/
theorem terminalAnnular_cutoff_spatial_algebra
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (e : Space ≃L[ℝ] Space) (ν σ : ℝ)
    (W : Velocity) (P : Pressure) (low : Space → Space) (z : Spacetime)
    (hW : ContDiff ℝ ∞ (fun x => W (x, z.2))) (hP : DifferentiableAt ℝ (fun x => P (x, z.2)) z.1)
    (L : Space →L[ℝ] Space) :
    let V : Velocity := fun q => χ q.1 • W q
    let Q : Pressure := fun q => χ q.1 * P q
    L (V z) + ν • affineDiffusion e V z - σ • spatialPressureGradient Q z -
      spatialFDeriv V z (χ z.1 • low z.1) + affineLowFrequencyCutoffResidual e ν σ χ W P low z =
      χ z.1 • (L (W z) + ν • affineDiffusion e W z - σ • spatialPressureGradient P z -
        spatialFDeriv W z (low z.1)) := by
  intro V Q
  let y := z.1
  let l := low y
  let a := χ y
  let v := W z
  let p := P z
  let S := spatialFDeriv V z
  let D := spatialFDeriv W z
  let Dχ := fderiv ℝ χ y
  let g (i : Fin 3) := Dχ (basis i)
  let E := affineDiffusionCutoffError e χ W z
  have hχ' := hχ.differentiable (by simp) y
  have hW' := hW.differentiable (by simp) y
  have hc : a • l + (1 - a) • l = l := by rw [← add_smul, add_comm, sub_add_cancel, one_smul]
  have ht : S (a • l) + S ((1 - a) • l) = a • D l + Dχ l • v := by
    rw [← map_add, hc]
    exact spatialFDeriv_cutoff hχ' hW' l
  have hD : affineDiffusion e V z = a • affineDiffusion e W z + E := affineDiffusion_cutoff e z hχ hW
  have hP' : spatialPressureGradient Q z = a • spatialPressureGradient P z + p • g :=
    spatialPressureGradient_cutoff hχ' hP
  change L (a • v) + ν • affineDiffusion e V z - σ • spatialPressureGradient Q z - S (a • l) +
      (Dχ l • v - ν • E + (σ * p) • g - S ((1 - a) • l)) = _
  rw [map_smul, hD, hP']
  simp only [smul_add, smul_sub, smul_smul]
  rw [mul_comm ν a, mul_comm σ a]
  have ht' : S ((1 - a) • l) = a • D l + Dχ l • v - S (a • l) := eq_sub_of_add_eq (by rw [add_comm, ht])
  rw [ht']
  change _ = a • L v + (a * ν) • affineDiffusion e W z -
    (a * σ) • spatialPressureGradient P z - a • D l
  abel

theorem affineDiffusion_terminal_parabolicFrame (scale : ℝˣ) (e : Space ≃L[ℝ] Space)
    (w : Velocity) (z : Spacetime) (hw : ContDiff ℝ ∞ (fun y => w (y, z.2))) :
    affineDiffusion (parabolicFrame (fun _ => scale) (fun _ => e) z.2) w z =
      (scale : ℝ) ^ 2 • affineDiffusion e w z := by
  let f (y : Space) := w (y, z.2)
  let a : ℝ := scale
  simp only [affineDiffusion, parabolicFrame_symm_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let v := e.symm (basis i)
  change fderiv ℝ (fun x => fderiv ℝ f x (a • v)) z.1 (a • v) =
    a ^ 2 • fderiv ℝ (fun x => fderiv ℝ f x v) z.1 v
  have hv : ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) := (hw.fderiv_right (by simp)).clm_apply contDiff_const
  have he : (fun x => fderiv ℝ f x (a • v)) = a • (fun x => fderiv ℝ f x v) :=
    funext fun x => map_smul (fderiv ℝ f x) a v
  rw [he, fderiv_const_smul (hv.differentiable (by simp) _), ContinuousLinearMap.smul_apply,
    map_smul, smul_smul, ← sq]

/-- The exact physical Laplacian becomes metric diffusion on the chart. -/
theorem terminalAnnular_metricDiffusion
    (scale : ℝˣ) (e : Space ≃L[ℝ] Space) (ν : ℝ) (center y : Space) (τ : ℝ)
    {v : Space → Space} (hv : ContDiff ℝ ∞ v) :
    let B := parabolicFrame (fun _ => scale) (fun _ => e) τ
    let W : Velocity := fun z => spatialTranspose B.toContinuousLinearMap (v (B z.1 + center))
    spatialTranspose B.toContinuousLinearMap ((scale : ℝ)⁻¹ ^ 2 • (ν • spatialLaplacian v (B y + center))) =
      ν • affineDiffusion e W (y, τ) := by
  intro B W
  let T := spatialTranspose B.toContinuousLinearMap
  have hcont : ContDiff ℝ ∞ (fun x => W (x, τ)) := T.contDiff.comp (hv.comp (B.contDiff.add contDiff_const))
  have hphys : affineDiffusion B W (y, τ) = T (spatialLaplacian v (B y + center)) :=
    affineDiffusion_terminal_affineSlice hv B center y τ
  rw [map_smul, map_smul]
  change (scale : ℝ)⁻¹ ^ 2 • ν • T (spatialLaplacian v (B y + center)) = _
  rw [← hphys, affineDiffusion_terminal_parabolicFrame scale e W (y, τ) hcont, smul_smul, smul_smul]
  congr 1
  field_simp [scale.ne_zero]

/-- The derivative of the parabolic frame transpose contributes the
    original stretching operator in the cutoff one-form coordinates. -/
theorem terminalAnnular_frameStretch
    (scale : ℝˣ) (e : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space) (v : Space) (τ : ℝ) :
    let B := parabolicFrame (fun _ => scale) (fun _ => e) τ
    spatialTranspose ((scale : ℝ)⁻¹ • F') v =
      spatialTranspose (e.symm.toContinuousLinearMap.comp F') (spatialTranspose B.toContinuousLinearMap v) := by
  intro B
  have hB : B.toContinuousLinearMap = (scale : ℝ)⁻¹ • e.toContinuousLinearMap := parabolicFrame_toCLM _ _ _
  rw [spatialTranspose_comp, ContinuousLinearMap.comp_apply, hB, map_smul, map_smul,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul, spatialTranspose_symm_apply, map_smul]

/-- The chart velocity minus the low velocity is the negative Taylor
    remainder, expressed in the original physical coordinates. -/
theorem terminalAnnular_lowRelativeDrift
    (scale : ℝˣ) (e : Space ≃L[ℝ] Space) (low : Space → Space) (center y : Space) (τ : ℝ) :
    let a : ℝ := scale
    let σ := a⁻¹ ^ 2
    let B := parabolicFrame (fun _ => scale) (fun _ => e) τ
    let A := fderiv ℝ low center
    let F' := σ • A.comp e.toContinuousLinearMap
    let B' : Space →L[ℝ] Space := a⁻¹ • F'
    B' y + σ • low center - σ • low (B y + center) =
      B (-(parabolicAffineRemainderDrift a e low center y)) := by
  intro a σ B A F' B'
  have hB (x : Space) : B x = a⁻¹ • e x := parabolicFrame_apply _ _ _ _
  have hB' : B' y = σ • A (a⁻¹ • e y) := by
    simp only [B', F', ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul]
    rw [mul_comm a⁻¹ σ]
    rfl
  rw [hB y, hB _, add_comm (a⁻¹ • e y) center, hB']
  simp only [parabolicAffineRemainderDrift, map_neg, map_smul, ContinuousLinearEquiv.apply_symm_apply,
    smul_neg, smul_smul, spatialAffineRemainder]
  change _ = -((a⁻¹ * a⁻¹) • (low (center + a⁻¹ • e y) - low center - a⁻¹ • A (e y)))
  rw [← sq, show a⁻¹ ^ 2 = σ from rfl]
  simp only [smul_sub, smul_smul]
  abel

/-- The physical high convection in the preprojected equation gives the
    same affine cutoff high source used in the original work balance. -/
theorem terminalAnnular_affineRawHigh
    {T ν τ origin M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space)
    (center : ℝ → Space) (χ : Space → ℝ) (y : Space)
    (ht : physicalTime scale origin τ ∈ Ico 0 T) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let w (x : Space) := u (x, clock τ)
    let X := B τ y + center τ
    let U₀ := periodicLowFrequencyVelocity M w
    periodicAffineLowCutoffHighConvection M scale origin F center χ u (y, τ) =
      -(χ y • spatialTranspose (B τ).toContinuousLinearMap ((scale : ℝ)⁻¹ ^ 2 • fderiv ℝ w X (w X - U₀ X))) := by
  intro clock B w X U₀
  let a : ℝ := scale
  let e := F τ
  let Be := (B τ).toContinuousLinearMap
  let TBe := spatialTranspose Be
  let raw := affineOneForm clock center B u
  let d := a⁻¹ • e.symm (w X - U₀ X)
  have hd := TBe.hasFDerivAt.comp y
    (((smooth_space_slice hu.velocitySmooth ht).differentiable (by simp) X).hasFDerivAt.comp y
      ((B τ).toContinuousLinearMap.hasFDerivAt.add_const (center τ)))
  change HasFDerivAt (fun x => raw (x, τ)) (TBe.comp ((fderiv ℝ w X).comp Be)) y at hd
  have hBd : Be d = (scale : ℝ)⁻¹ ^ 2 • (w X - U₀ X) := by
    change B τ d = _
    rw [parabolicFrame_apply]
    change a⁻¹ • e (a⁻¹ • e.symm (w X - U₀ X)) = _
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul, ← sq]
  change -(χ y • fderiv ℝ (fun x => raw (x, τ)) y d) = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hBd, map_smul]

end NavierStokes
