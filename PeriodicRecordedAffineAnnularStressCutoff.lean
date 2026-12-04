import PeriodicAffineHighVelocityDivergence
import PeriodicAffineHighReceiverPressure

open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 3700000 in
/-- The physical divergence of the stress of a cutoff affine one-form
    uses the square of its cutoff in the interior. The two product
    derivatives contribute the signed cutoff term in the same chart. -/
theorem parabolicAffineCutoff_stressDivergence_eq
    (scale : ℝˣ) (F : Space ≃L[ℝ] Space) (center y : Space)
    {v : Space → Space} (hv : Differentiable ℝ v)
    (hDiv : ∀ x, spatialDivergence v x = 0)
    {χ : Space → ℝ} (hχ : DifferentiableAt ℝ χ y) :
    let B := parabolicFrame (fun _ : ℝ => scale) (fun _ => F) 0
    let X (x : Space) := B x + center
    let A := spatialTranspose B.toContinuousLinearMap
    let W (x : Space) := A (v (X x))
    let Wcut (x : Space) := χ x • W x
    let raised := affineSharp F ∘ W
    let raisedCut := affineSharp F ∘ Wcut
    let σ := (scale : ℝ)⁻¹ ^ 2
    fderiv ℝ Wcut y (raisedCut y) + spatialDivergence raisedCut y • Wcut y =
      χ y ^ 2 • A (σ • fderiv ℝ v (X y) (v (X y))) +
        (2 * χ y * fderiv ℝ χ y (raised y)) • W y := by
  intro B X A W Wcut raised raisedCut σ
  have hRaise : raised = fun x => (scale : ℝ)⁻¹ • F.symm (v (X x)) := by
    funext x
    change affineSharp F (spatialTranspose B.toContinuousLinearMap (v (X x))) = _
    rw [show B.toContinuousLinearMap = (scale : ℝ)⁻¹ • F.toContinuousLinearMap from
      parabolicFrame_toCLM _ _ _, map_smul, ContinuousLinearMap.smul_apply, map_smul,
      affineSharp_spatialTranspose]
  have hRaiseCut : raisedCut = fun x => χ x • raised x :=
    funext fun x => map_smul (affineSharp F) (χ x) (W x)
  have hDivRaise : spatialDivergence raised y = 0 := by
    rw [hRaise]
    simpa only [X, B, parabolicFrame_apply] using
      spatialDivergence_parabolicAffineVelocity scale F center hv hDiv y
  have hX : HasFDerivAt X B.toContinuousLinearMap y := B.toContinuousLinearMap.hasFDerivAt.add_const center
  have hW : HasFDerivAt W (A.comp ((fderiv ℝ v (X y)).comp B.toContinuousLinearMap)) y :=
    A.hasFDerivAt.comp y ((hv (X y)).hasFDerivAt.comp y hX)
  have hDivCut : spatialDivergence raisedCut y = fderiv ℝ χ y (raised y) := by
    rw [hRaiseCut]
    exact spatialDivergence_cutoff_of_solenoidal hχ
      ((affineSharp F).differentiableAt.comp y hW.differentiableAt) hDivRaise
  have hBv : B (raised y) = σ • v (X y) := by
    rw [hRaise, map_smul, show B ((F.symm) (v (X y))) = (scale : ℝ)⁻¹ • v (X y) by
      rw [parabolicFrame_apply, F.apply_symm_apply], smul_smul]
    rw [show σ = (scale : ℝ)⁻¹ * (scale : ℝ)⁻¹ by dsimp only [σ]; ring]
  have hTransport : fderiv ℝ W y (raised y) = A (σ • fderiv ℝ v (X y) (v (X y))) := by
    rw [hW.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change A (fderiv ℝ v (X y) (B (raised y))) = _
    rw [hBv, map_smul]
  have hProduct :
      fderiv ℝ Wcut y (χ y • raised y) =
        χ y • fderiv ℝ W y (χ y • raised y) + (fderiv ℝ χ y (χ y • raised y)) • W y := by
    change fderiv ℝ (fun x => χ x • W x) y (χ y • raised y) = _
    rw [fderiv_fun_smul hχ hW.differentiableAt]
    rfl
  rw [hRaiseCut, hProduct, map_smul, map_smul, hTransport]
  change _ + spatialDivergence (fun x => χ x • raised x) y • Wcut y = _
  rw [← hRaiseCut, hDivCut]
  change _ + fderiv ℝ χ y (raised y) • (χ y • W y) = _
  rw [smul_smul, smul_smul, add_assoc, ← add_smul, pow_two]
  congr 2
  simp only [smul_eq_mul]
  ring

#print axioms parabolicAffineCutoff_stressDivergence_eq

end NavierStokes
