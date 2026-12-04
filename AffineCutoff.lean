import ParabolicAffineMomentum

/-!
# Spatial cutoff identities in an affine chart

The metric diffusion is the sum of second derivatives in the pulled-back
basis directions. The product rule in those directions gives the exact
cutoff-shell terms in diffusion, pressure and divergence.
-/

open Set
open scoped ContDiff

namespace NavierStokes

private theorem fderiv_cutoff_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : Space → ℝ} {f : Space → E} {x : Space}
    (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f x) (v : Space) :
    fderiv ℝ (fun y => χ y • f y) x v =
      χ x • fderiv ℝ f x v + fderiv ℝ χ x v • f x := by
  rw [fderiv_fun_smul hχ hf, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]

theorem spatialFDeriv_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : Space → ℝ} {f : Spacetime → E} {z : Spacetime}
    (hχ : DifferentiableAt ℝ χ z.1) (hf : DifferentiableAt ℝ (fun y => f (y, z.2)) z.1) (v : Space) :
    spatialFDeriv (fun q => χ q.1 • f q) z v =
      χ z.1 • spatialFDeriv f z v + fderiv ℝ χ z.1 v • f z :=
  fderiv_cutoff_apply hχ hf v

theorem spatialPressureGradient_cutoff {χ : Space → ℝ} {p : Pressure} {z : Spacetime}
    (hχ : DifferentiableAt ℝ χ z.1) (hp : DifferentiableAt ℝ (fun y => p (y, z.2)) z.1) :
    spatialPressureGradient (fun q => χ q.1 * p q) z =
      χ z.1 • spatialPressureGradient p z + p z • (fun i => fderiv ℝ χ z.1 (basis i)) := by
  funext i
  change spatialFDeriv (fun q => χ q.1 • p q) z (basis i) =
    χ z.1 • spatialFDeriv p z (basis i) + p z • fderiv ℝ χ z.1 (basis i)
  rw [spatialFDeriv_cutoff hχ hp]
  simp only [smul_eq_mul, mul_comm (p z)]

noncomputable def metricCutoffLaplacian (e : Space ≃L[ℝ] Space) (χ : Space → ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ χ y (e.symm (basis i))) x (e.symm (basis i))

noncomputable def affineDiffusionCutoffError (e : Space ≃L[ℝ] Space) (χ : Space → ℝ)
    (W : Velocity) (z : Spacetime) : Space :=
  metricCutoffLaplacian e χ z.1 • W z +
    (2 : ℝ) • ∑ i : Fin 3, fderiv ℝ χ z.1 (e.symm (basis i)) • spatialFDeriv W z (e.symm (basis i))

private theorem second_directional_cutoff {χ : Space → ℝ} {w : Space → Space}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w) (x v : Space) :
    fderiv ℝ (fun y => fderiv ℝ (fun a => χ a • w a) y v) x v =
      χ x • fderiv ℝ (fun y => fderiv ℝ w y v) x v +
        fderiv ℝ (fun y => fderiv ℝ χ y v) x v • w x +
        (2 : ℝ) • (fderiv ℝ χ x v • fderiv ℝ w x v) := by
  let Dχ (y : Space) := fderiv ℝ χ y v
  let Dw (y : Space) := fderiv ℝ w y v
  have hχ' : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hw' : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  have hDχ : Differentiable ℝ Dχ := (hχ'.clm_apply contDiff_const).differentiable (by simp)
  have hDw : Differentiable ℝ Dw := (hw'.clm_apply contDiff_const).differentiable (by simp)
  have hc := hχ.differentiable (by simp)
  have hf := hw.differentiable (by simp)
  have he : (fun y => fderiv ℝ (fun a => χ a • w a) y v) =
      (fun y => χ y • Dw y + Dχ y • w y) :=
    funext fun y => fderiv_cutoff_apply (hc y) (hf y) v
  have hχDw : DifferentiableAt ℝ (fun y => χ y • Dw y) x := (hc.smul hDw) x
  have hDχw : DifferentiableAt ℝ (fun y => Dχ y • w y) x := (hDχ.smul hf) x
  rw [he, fderiv_fun_add hχDw hDχw, ContinuousLinearMap.add_apply,
    fderiv_cutoff_apply (hc x) (hDw x), fderiv_cutoff_apply (hDχ x) (hf x)]
  dsimp only [Dχ, Dw]
  module

theorem affineDiffusion_cutoff {χ : Space → ℝ} {W : Velocity} (e : Space ≃L[ℝ] Space) (z : Spacetime)
    (hχ : ContDiff ℝ ∞ χ) (hW : ContDiff ℝ ∞ (fun y => W (y, z.2))) :
    affineDiffusion e (fun q => χ q.1 • W q) z =
      χ z.1 • affineDiffusion e W z + affineDiffusionCutoffError e χ W z := by
  let w (x : Space) := W (x, z.2)
  let d (i : Fin 3) := e.symm (basis i)
  let L (i : Fin 3) := fderiv ℝ (fun y => fderiv ℝ w y (d i)) z.1 (d i)
  let a (i : Fin 3) := fderiv ℝ (fun y => fderiv ℝ χ y (d i)) z.1 (d i)
  let m (i : Fin 3) := fderiv ℝ χ z.1 (d i) • fderiv ℝ w z.1 (d i)
  calc
    _ = ∑ i : Fin 3, (χ z.1 • L i + a i • W z + (2 : ℝ) • m i) :=
      Finset.sum_congr rfl fun i _ => second_directional_cutoff hχ hW z.1 (d i)
    _ = _ := by
      change (∑ i : Fin 3, (χ z.1 • L i + a i • W z + (2 : ℝ) • m i)) =
        χ z.1 • (∑ i : Fin 3, L i) + ((∑ i : Fin 3, a i) • W z + (2 : ℝ) • ∑ i : Fin 3, m i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, Finset.smul_sum]
      abel

noncomputable def scaledCutoff (R : ℝ) (χ : Space → ℝ) (x : Space) : ℝ := χ (R⁻¹ • x)

theorem fderiv_scaledCutoff_apply {χ : Space → ℝ} (hχ : Differentiable ℝ χ) (R : ℝ) (x v : Space) :
    fderiv ℝ (scaledCutoff R χ) x v = R⁻¹ * fderiv ℝ χ (R⁻¹ • x) v := by
  let L : Space →L[ℝ] Space := R⁻¹ • ContinuousLinearMap.id ℝ Space
  have h : HasFDerivAt (scaledCutoff R χ) ((fderiv ℝ χ (R⁻¹ • x)).comp L) x :=
    (hχ (R⁻¹ • x)).hasFDerivAt.comp x L.hasFDerivAt
  rw [h.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

theorem metricCutoffLaplacian_scaledCutoff {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (R : ℝ) (e : Space ≃L[ℝ] Space) (x : Space) :
    metricCutoffLaplacian e (scaledCutoff R χ) x =
      R⁻¹ ^ 2 * metricCutoffLaplacian e χ (R⁻¹ • x) := by
  have hχ' : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  unfold metricCutoffLaplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let d := e.symm (basis i)
  let f (y : Space) := fderiv ℝ χ y d
  have hf : Differentiable ℝ f := (hχ'.clm_apply contDiff_const).differentiable (by simp)
  have hpos : Differentiable ℝ (fun y : Space => R⁻¹ • y) :=
    (R⁻¹ • ContinuousLinearMap.id ℝ Space).differentiable
  have hfscaled : Differentiable ℝ (scaledCutoff R f) := hf.comp hpos
  have he : (fun y => fderiv ℝ (scaledCutoff R χ) y d) = R⁻¹ • scaledCutoff R f :=
    funext fun y => fderiv_scaledCutoff_apply (hχ.differentiable (by simp)) R y d
  change fderiv ℝ (fun y => fderiv ℝ (scaledCutoff R χ) y d) x d =
    R⁻¹ ^ 2 * fderiv ℝ f (R⁻¹ • x) d
  rw [he, fderiv_const_smul (hfscaled x), ContinuousLinearMap.smul_apply,
    fderiv_scaledCutoff_apply hf, smul_eq_mul, ← mul_assoc, ← sq]

theorem norm_affineDiffusionCutoffError_scaledCutoff_le {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hR : 0 < R) (e : Space ≃L[ℝ] Space) (W : Velocity) (z : Spacetime) :
    ‖affineDiffusionCutoffError e (scaledCutoff R χ) W z‖ ≤
      R⁻¹ ^ 2 * (|metricCutoffLaplacian e χ (R⁻¹ • z.1)| * ‖W z‖) +
      (2 * R⁻¹) * ∑ i : Fin 3, |fderiv ℝ χ (R⁻¹ • z.1) (e.symm (basis i))| *
        ‖spatialFDeriv W z (e.symm (basis i))‖ := by
  let L := metricCutoffLaplacian e χ (R⁻¹ • z.1)
  let d (i : Fin 3) := e.symm (basis i)
  let a (i : Fin 3) := fderiv ℝ χ (R⁻¹ • z.1) (d i)
  let v (i : Fin 3) := spatialFDeriv W z (d i)
  have he : affineDiffusionCutoffError e (scaledCutoff R χ) W z =
      (R⁻¹ ^ 2 * L) • W z + (2 * R⁻¹) • ∑ i, a i • v i := by
    simp only [affineDiffusionCutoffError, metricCutoffLaplacian_scaledCutoff hχ,
      fderiv_scaledCutoff_apply (hχ.differentiable (by simp))]
    change (R⁻¹ ^ 2 * L) • W z + (2 : ℝ) • (∑ i : Fin 3, (R⁻¹ * a i) • v i) = _
    have hs : (∑ i : Fin 3, (R⁻¹ * a i) • v i) = R⁻¹ • ∑ i : Fin 3, a i • v i := by
      rw [Finset.smul_sum]
      simp only [smul_smul]
    rw [hs, smul_smul]
  rw [he]
  calc
    _ ≤ ‖(R⁻¹ ^ 2 * L) • W z‖ + ‖(2 * R⁻¹) • ∑ i : Fin 3, a i • v i‖ := norm_add_le _ _
    _ = R⁻¹ ^ 2 * (|L| * ‖W z‖) + (2 * R⁻¹) * ‖∑ i : Fin 3, a i • v i‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg R⁻¹),
        abs_of_nonneg (inv_nonneg.mpr hR.le), abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), mul_assoc]
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [norm_smul, Real.norm_eq_abs] using (norm_sum_le Finset.univ (fun i : Fin 3 => a i • v i))

private theorem sum_basis_smul (u : Space) : (∑ i : Fin 3, u i • basis i) = u := by
  ext j
  simp [basis, Finset.sum_apply, Pi.single_apply]

/-- The localized velocity has exactly the divergence defect generated by the cutoff. -/
theorem SolvesOn.affineOneForm_cutoff_divergence {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (clock : ℝ → ℝ) (center : ℝ → Space) (B : ℝ → Space ≃L[ℝ] Space) (z : Spacetime)
    (ht : clock z.2 ∈ Ico 0 T) {χ : Space → ℝ} (hχ : DifferentiableAt ℝ χ z.1) :
    let W := affineOneForm clock center B u
    let v (q : Spacetime) := affineSharp (B q.2) (W q)
    (∑ i : Fin 3, spatialFDeriv (fun q => affineSharp (B q.2) (χ q.1 • W q)) z (basis i) i) =
      fderiv ℝ χ z.1 (v z) := by
  intro W v
  have hvel : (fun y => v (y, z.2)) =
      fun y => (B z.2).symm (u (B z.2 y + center z.2, clock z.2)) := by
    funext y
    exact affineSharp_spatialTranspose (B z.2) (u (B z.2 y + center z.2, clock z.2))
  have hpos : ContDiff ℝ ∞ (fun y : Space => B z.2 y + center z.2) :=
    (B z.2).contDiff.add contDiff_const
  have hv : DifferentiableAt ℝ (fun y => v (y, z.2)) z.1 := by
    rw [hvel]
    have hv' : ContDiff ℝ ∞ (fun y => (B z.2).symm (u (B z.2 y + center z.2, clock z.2))) :=
      (B z.2).symm.contDiff.comp ((smooth_space_slice hu.velocitySmooth ht).comp hpos)
    exact (hv'.differentiable (by simp)) _
  have hcomp : (fun q => affineSharp (B q.2) (χ q.1 • W q)) = (fun q => χ q.1 • v q) :=
    funext fun q => map_smul (affineSharp (B q.2)) (χ q.1) (W q)
  have hdiv : (∑ i : Fin 3, spatialFDeriv v z (basis i) i) = 0 :=
    hu.affineOneForm_divergence clock center B z ht
  rw [hcomp]
  simp_rw [spatialFDeriv_cutoff hχ hv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv, mul_zero, zero_add]
  conv_rhs => rw [← sum_basis_smul (v z)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end NavierStokes
