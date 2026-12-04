import AffineCutoff

open Filter Set
open scoped ContDiff Topology

namespace NavierStokes

/-- A second directional derivative of a smooth cutoff is evaluation of
    its second Fréchet derivative. -/
theorem cutoff_second_directional_eq_fderiv_fderiv
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (x v : Space) :
    fderiv ℝ (fun y => fderiv ℝ χ y v) x v =
      (fderiv ℝ (fderiv ℝ χ) x v) v := by
  have hχ' : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hf : DifferentiableAt ℝ (fderiv ℝ χ) x := (hχ'.differentiable (by simp)) x
  have hd := hf.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have he := congrArg (fun A : Space →L[ℝ] ℝ => A v) hd.fderiv
  simpa using he

end NavierStokes
