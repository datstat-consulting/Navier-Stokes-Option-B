import PeriodicRecordedAffineAnnularSplit

open Set
open scoped ContDiff

namespace NavierStokes

private theorem coordinateDerivative_re_terminal {f : Space → ℂ} (hf : Differentiable ℝ f)
    (i : Fin 3) (x : Space) :
    coordinateDerivative i (fun y => (f y).re) x = (complexSpatialDerivative i f x).re := by
  have hd := Complex.reCLM.hasFDerivAt.comp x (hf x).hasFDerivAt
  have he : fderiv ℝ (fun y => (f y).re) x = Complex.reCLM.comp (fderiv ℝ f x) := hd.fderiv
  rw [coordinateDerivative, he]
  rfl

/-- The finite physical projection commutes with the constant-coefficient
    viscous term, including in the real spatial representative. -/
theorem periodicTerminalSectionRead_viscous_eq_spatialLaplacian
    (ν : ℝ) (O : Finset WaveVector) (c : WaveVector → ComplexVelocity) (x : Space) :
    periodicTerminalSectionRead O (fun k => -(viscousRate ν k : ℂ) • c k) x =
      ν • spatialLaplacian (periodicTerminalSectionRead O c) x := by
  funext i
  let f := scalarPolynomial O (fun k => c k i)
  have hf : ContDiff ℝ ∞ f := smooth_scalarPolynomial _ _
  have hpartial (j : Fin 3) : coordinateDerivative j (fun y => periodicTerminalSectionRead O c y i) =
      fun y => (complexSpatialDerivative j f y).re :=
    funext (coordinateDerivative_re_terminal (hf.differentiable (by simp)) j)
  have hsecond (j : Fin 3) : Differentiable ℝ (complexSpatialDerivative j f) := by
    have hs : ContDiff ℝ ∞ (complexSpatialDerivative j f) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    exact hs.differentiable (by simp)
  have hLap : spatialLaplacian (periodicTerminalSectionRead O c) x i = (complexSpatialLaplacian f x).re := by
    unfold spatialLaplacian complexSpatialLaplacian
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpartial, coordinateDerivative_re_terminal (hsecond j)]
  rw [Pi.smul_apply, smul_eq_mul, hLap]
  change _ = ν * (complexSpatialLaplacian (scalarPolynomial O (fun k => c k i)) x).re
  rw [scalarPolynomial_laplacian]
  have heq : periodicTerminalSectionRead O (fun k => -(viscousRate ν k : ℂ) • c k) x i =
      ((ν : ℂ) * scalarPolynomial O (fun k => (-((2 * Real.pi) ^ 2 * waveLengthSq k) : ℝ) * c k i) x).re := by
    unfold periodicTerminalSectionRead scalarPolynomial
    rw [Finset.mul_sum]
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [viscousRate, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem fderiv_terminal_affinePullback_apply {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : Space → E} (hf : Differentiable ℝ f) (L : E →L[ℝ] E')
    (B : Space ≃L[ℝ] Space) (center y d : Space) :
    fderiv ℝ (fun x => L (f (B x + center))) y d = L (fderiv ℝ f (B y + center) (B d)) := by
  have hB := B.toContinuousLinearMap.hasFDerivAt (x := y) |>.add_const center
  have h := L.hasFDerivAt.comp y ((hf (B y + center)).hasFDerivAt.comp y hB)
  exact congrArg (fun D : Space →L[ℝ] E' => D d) h.fderiv

private theorem coordinateDerivative_terminal_component {f : Space → Space} (hf : Differentiable ℝ f)
    (i j : Fin 3) (x : Space) :
    coordinateDerivative j (fun y => f y i) x = fderiv ℝ f x (basis j) i := by
  have h := (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x (hf x).hasFDerivAt
  exact congrArg (fun D : Space →L[ℝ] ℝ => D (basis j)) h.fderiv

private theorem spatialLaplacian_terminal_eq_trace {f : Space → Space} (hf : ContDiff ℝ ∞ f) (x : Space) :
    spatialLaplacian f x = ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ f y (basis j)) x (basis j) := by
  funext i
  simp only [spatialLaplacian, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show coordinateDerivative j (fun y => f y i) = fun y => fderiv ℝ f y (basis j) i from
    funext (coordinateDerivative_terminal_component (hf.differentiable (by simp)) i j)]
  have hg : ContDiff ℝ ∞ (fun y => fderiv ℝ f y (basis j)) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact coordinateDerivative_terminal_component (hg.differentiable (by simp)) i j x

/-- The constant-in-space metric diffusion of the pulled-back finite slice
    is the pullback of its physical Laplacian. -/
theorem affineDiffusion_terminal_affineSlice
    {f : Space → Space} (hf : ContDiff ℝ ∞ f) (B : Space ≃L[ℝ] Space) (center y : Space) (τ : ℝ) :
    let W : Velocity := fun z => spatialTranspose B.toContinuousLinearMap (f (B z.1 + center))
    affineDiffusion B W (y, τ) = spatialTranspose B.toContinuousLinearMap (spatialLaplacian f (B y + center)) := by
  intro W
  let L := spatialTranspose B.toContinuousLinearMap
  unfold affineDiffusion
  rw [spatialLaplacian_terminal_eq_trace hf, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let g (z : Space) := fderiv ℝ f z (basis j)
  have hg : ContDiff ℝ ∞ g := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hEq : (fun x => spatialFDeriv W (x, τ) (B.symm (basis j))) = fun x => L (g (B x + center)) := by
    funext x
    change fderiv ℝ (fun z => L (f (B z + center))) x (B.symm (basis j)) = _
    rw [fderiv_terminal_affinePullback_apply (hf.differentiable (by simp)), B.apply_symm_apply]
  change fderiv ℝ (fun x => spatialFDeriv W (x, τ) (B.symm (basis j))) y (B.symm (basis j)) = _
  rw [hEq, fderiv_terminal_affinePullback_apply (hg.differentiable (by simp)), B.apply_symm_apply]

/-- The filtered pressure gradient transforms by the same spatial transpose
    as the force. -/
theorem spatialPressureGradient_terminal_affineSlice
    {p : Space → ℝ} (hp : Differentiable ℝ p) (B : Space ≃L[ℝ] Space) (center y : Space) (τ : ℝ) :
    spatialPressureGradient (fun z => p (B z.1 + center)) (y, τ) =
      spatialTranspose B.toContinuousLinearMap (spatialGradient p (B y + center)) := by
  funext i
  have hB := B.toContinuousLinearMap.hasFDerivAt (x := y) |>.add_const center
  have h := ((hp (B y + center)).hasFDerivAt.comp y hB).fderiv
  change fderiv ℝ (fun x => p (B x + center)) y = _ at h
  change fderiv ℝ (fun x => p (B x + center)) y (basis i) = _
  rw [h, ContinuousLinearMap.comp_apply, spatialTranspose_apply]
  have hsum (z : Space) : (∑ j : Fin 3, z j • basis j) = z := by
    ext j
    simp [basis, Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ p (B y + center) (B (basis i)) = _
  conv_lhs => rw [← hsum (B (basis i))]
  simp only [map_sum, map_smul, smul_eq_mul, spatialGradient, coordinateDerivative]
  rfl

end NavierStokes
