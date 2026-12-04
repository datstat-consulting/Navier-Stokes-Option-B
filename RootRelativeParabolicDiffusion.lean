import RootRelativeParabolicChart

open scoped ContDiff

namespace NavierStokes

private theorem fderiv_relativeSpatialPullback
    (q amplitude : ℝ) (E : Space ≃L[ℝ] Space) (d : Space)
    (u : Space → Space) (hu : Differentiable ℝ u) (x v : Space) :
    fderiv ℝ (fun z => amplitude • spatialTranspose E.toContinuousLinearMap (u (q • E z + d))) x v =
      (amplitude * q) • spatialTranspose E.toContinuousLinearMap
        (fderiv ℝ u (q • E x + d) (E v)) := by
  let A : Space →L[ℝ] Space := q • E.toContinuousLinearMap
  let P : Space →L[ℝ] Space := amplitude • spatialTranspose E.toContinuousLinearMap
  have hD : HasFDerivAt (fun z => P (u (A z + d)))
      (P.comp ((fderiv ℝ u (A x + d)).comp A)) x :=
    P.hasFDerivAt.comp x ((hu (A x + d)).hasFDerivAt.comp x (A.hasFDerivAt.add_const d))
  change fderiv ℝ (fun z => P (u (A z + d))) x v = _
  rw [hD.fderiv]
  simp only [ContinuousLinearMap.comp_apply, A, P, ContinuousLinearMap.smul_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, smul_smul]
  rw [mul_comm q amplitude]

/-- The two spatial derivatives of metric diffusion contribute two
    powers of the relative scale on top of the velocity factor. -/
theorem affineDiffusion_relativeParabolicFrame
    (q : ℝ) (rootFrame childFrame : Space ≃L[ℝ] Space) (d x : Space) (t : ℝ)
    (u : Space → Space) (hu : ContDiff ℝ ∞ u) :
    let E := relativeParabolicFrame rootFrame childFrame
    let y := q • E x + d
    affineDiffusion rootFrame
        (fun z => q • spatialTranspose E.toContinuousLinearMap (u (q • E z.1 + d))) (x, t) =
      q ^ 3 • spatialTranspose E.toContinuousLinearMap
        (affineDiffusion childFrame (fun z => u z.1) (y, t)) := by
  intro E y
  unfold affineDiffusion
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let vr := rootFrame.symm (basis i)
  let vc := childFrame.symm (basis i)
  let F (z : Space) := fderiv ℝ u z vc
  have hdir : E vr = vc := by
    change childFrame.symm (rootFrame (rootFrame.symm (basis i))) = childFrame.symm (basis i)
    rw [rootFrame.apply_symm_apply]
  have hfirst (z : Space) :
      fderiv ℝ (fun w => q • spatialTranspose E.toContinuousLinearMap (u (q • E w + d))) z vr =
        (q * q) • spatialTranspose E.toContinuousLinearMap (F (q • E z + d)) := by
    rw [fderiv_relativeSpatialPullback q q E d u (hu.differentiable (by simp)), hdir]
  have hF : Differentiable ℝ F := by
    have hu' : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
    have hF' : ContDiff ℝ ∞ F := hu'.clm_apply contDiff_const
    exact hF'.differentiable (by simp)
  change fderiv ℝ
    (fun z => fderiv ℝ (fun w => q • spatialTranspose E.toContinuousLinearMap (u (q • E w + d))) z vr)
    x vr = q ^ 3 • spatialTranspose E.toContinuousLinearMap (fderiv ℝ F y vc)
  rw [show (fun z => fderiv ℝ (fun w => q • spatialTranspose E.toContinuousLinearMap
        (u (q • E w + d))) z vr) =
      (fun z => (q * q) • spatialTranspose E.toContinuousLinearMap (F (q • E z + d))) from funext hfirst,
    fderiv_relativeSpatialPullback q (q * q) E d F hF, hdir]
  change ((q * q) * q) • spatialTranspose E.toContinuousLinearMap (fderiv ℝ F y vc) = _
  rw [show (q * q) * q = q ^ 3 by ring]

end NavierStokes
