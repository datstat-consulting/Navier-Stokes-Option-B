import RootRelativeParabolicChart

namespace NavierStokes

/-- Raising the index of a child covector in the root metric gives the
    corresponding contravariant relative pullback. -/
theorem affineSharp_relativeParabolicFrame (rootFrame childFrame : Space ≃L[ℝ] Space)
    (u : Space) :
    let E := relativeParabolicFrame rootFrame childFrame
    affineSharp rootFrame (spatialTranspose E.toContinuousLinearMap u) =
      E.symm (affineSharp childFrame u) := by
  intro E
  have he : E.toContinuousLinearMap.comp rootFrame.symm.toContinuousLinearMap =
      childFrame.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    change childFrame.symm (rootFrame (rootFrame.symm x)) = childFrame.symm x
    rw [rootFrame.apply_symm_apply]
  have hdual := congrArg (fun L : Space →L[ℝ] Space => spatialTranspose L u) he
  change spatialTranspose (E.toContinuousLinearMap.comp rootFrame.symm.toContinuousLinearMap) u =
    spatialTranspose childFrame.symm.toContinuousLinearMap u at hdual
  rw [spatialTranspose_comp, ContinuousLinearMap.comp_apply] at hdual
  unfold affineSharp
  simp only [ContinuousLinearMap.comp_apply, hdual]
  change rootFrame.symm (spatialTranspose childFrame.symm.toContinuousLinearMap u) =
    rootFrame.symm (childFrame (childFrame.symm (spatialTranspose childFrame.symm.toContinuousLinearMap u)))
  rw [childFrame.apply_symm_apply]

/-- The mixed convection of two child one-forms transforms with the
    same cubic factor as the normalized force. The two velocity slots
    may be distinct, as in the signed mask increment. -/
theorem fderiv_relativeParabolicConvection (q : ℝ)
    (rootFrame childFrame : Space ≃L[ℝ] Space)
    (u v : Space → Space) (hv : Differentiable ℝ v) (d x : Space) :
    let E := relativeParabolicFrame rootFrame childFrame
    let y := q • E x + d
    fderiv ℝ (fun z => q • spatialTranspose E.toContinuousLinearMap (v (q • E z + d))) x
        (affineSharp rootFrame (q • spatialTranspose E.toContinuousLinearMap (u y))) =
      q ^ 3 • spatialTranspose E.toContinuousLinearMap
        (fderiv ℝ v y (affineSharp childFrame (u y))) := by
  intro E y
  let A : Space →L[ℝ] Space := q • E.toContinuousLinearMap
  let P : Space →L[ℝ] Space := q • spatialTranspose E.toContinuousLinearMap
  have hD : HasFDerivAt (fun z => P (v (A z + d))) (P.comp ((fderiv ℝ v y).comp A)) x :=
    P.hasFDerivAt.comp x ((hv y).hasFDerivAt.comp x (A.hasFDerivAt.add_const d))
  change fderiv ℝ (fun z => P (v (A z + d))) x
      (affineSharp rootFrame (q • spatialTranspose E.toContinuousLinearMap (u y))) = _
  rw [hD.fderiv]
  have hsharp : affineSharp rootFrame (spatialTranspose E.toContinuousLinearMap (u y)) =
      E.symm (affineSharp childFrame (u y)) :=
    affineSharp_relativeParabolicFrame rootFrame childFrame (u y)
  rw [map_smul, hsharp]
  simp only [ContinuousLinearMap.comp_apply, A, P, ContinuousLinearMap.smul_apply,
    map_smul, ContinuousLinearEquiv.coe_coe, E.apply_symm_apply, smul_smul]
  rw [show q * (q * q) = q ^ 3 by ring]

end NavierStokes
