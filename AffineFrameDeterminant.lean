import AffineOneForm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Volume preservation of the affine frame

The frame matrix is written in the spatial coordinate basis. The linear
evolution with trace-free coefficient preserves its determinant on a closed
time interval.
-/

open Set

namespace NavierStokes

noncomputable def spatialFrameMatrix (F : Space →L[ℝ] Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => F (basis j) i

/-- The coordinate determinant agrees with the basis-independent
    determinant used for volume and dissipation. -/
theorem spatialFrameMatrix_det_eq_linearMap_det (F : Space →L[ℝ] Space) :
    (spatialFrameMatrix F).det = LinearMap.det F.toLinearMap := by
  let b := Pi.basisFun ℝ (Fin 3)
  have h : spatialFrameMatrix F = LinearMap.toMatrix b b F.toLinearMap := by
    ext i j
    simp [b, spatialFrameMatrix, basis]
  rw [h, LinearMap.det_toMatrix]

@[simp] theorem spatialFrameMatrix_one : spatialFrameMatrix (1 : Space →L[ℝ] Space) = 1 := by
  ext i j
  simp [spatialFrameMatrix, Matrix.one_apply, basis, Pi.single_apply]

theorem spatialFrameMatrix_comp (A F : Space →L[ℝ] Space) :
    spatialFrameMatrix (A.comp F) = spatialFrameMatrix A * spatialFrameMatrix F := by
  ext i j
  have h : (∑ k : Fin 3, F (basis j) k • basis k) = F (basis j) := by
    ext l
    simp [basis, Finset.sum_apply, Pi.single_apply]
  change A (F (basis j)) i = _
  conv_lhs => rw [← h]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, spatialFrameMatrix]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

@[simp] theorem spatialFrameMatrix_smul (σ : ℝ) (A : Space →L[ℝ] Space) :
    spatialFrameMatrix (σ • A) = σ • spatialFrameMatrix A := by
  rfl

theorem trace_spatialFrameMatrix_fderiv {U : Space → Space} (hU : Differentiable ℝ U) (x : Space) :
    Matrix.trace (spatialFrameMatrix (fderiv ℝ U x)) = spatialDivergence U x := by
  unfold Matrix.trace Matrix.diag spatialDivergence
  refine Finset.sum_congr rfl fun i _ => ?_
  let proj := (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)
  have h : HasFDerivAt (fun y => U y i) (proj.comp (fderiv ℝ U x)) x :=
    proj.hasFDerivAt.comp x (hU x).hasFDerivAt
  unfold coordinateDerivative
  rw [h.fderiv]
  rfl

set_option maxHeartbeats 750000 in
private theorem hasDerivWithinAt_det_fin_three_mul {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ} {J : Set ℝ} {τ : ℝ}
    (hF : ∀ i j, HasDerivWithinAt (fun s => F s i j) ((A * F τ) i j) J τ) :
    HasDerivWithinAt (fun s => (F s).det) (A.trace * (F τ).det) J τ := by
  have term (i j k : Fin 3) := ((hF 0 i).mul (hF 1 j)).mul (hF 2 k)
  have h := (((((term 0 1 2).sub (term 0 2 1)).sub (term 1 0 2)).add
    (term 1 2 0)).add (term 2 0 1)).sub (term 2 1 0)
  convert h using 1
  · funext t
    exact Matrix.det_fin_three (F t)
  · simp only [Matrix.det_fin_three, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, Pi.mul_apply]
    ring

/-- The determinant of the solution of the frame equation remains one
    throughout the interval when the coefficient has zero trace. -/
theorem spatialFrameMatrix_det_eq_one_of_trace_zero {r s : ℝ}
    {F A : ℝ → Space →L[ℝ] Space} {σ : ℝ} (hF₀ : F r = 1)
    (hF : ∀ t ∈ Icc r s, HasDerivWithinAt F (σ • (A t).comp (F t)) (Icc r s) t)
    (hA : ∀ t ∈ Icc r s, (spatialFrameMatrix (A t)).trace = 0) :
    ∀ t ∈ Icc r s, (spatialFrameMatrix (F t)).det = 1 := by
  let d (t : ℝ) := (spatialFrameMatrix (F t)).det
  have hd (t : ℝ) (ht : t ∈ Icc r s) : HasDerivWithinAt d 0 (Icc r s) t := by
    have h (i j : Fin 3) : HasDerivWithinAt (fun q => spatialFrameMatrix (F q) i j)
        (((σ • spatialFrameMatrix (A t)) * spatialFrameMatrix (F t)) i j) (Icc r s) t := by
      have h₁ := (hF t ht).clm_apply (hasDerivWithinAt_const t (Icc r s) (basis j))
      have h₂ := (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t h₁
      rw [Matrix.smul_mul, ← spatialFrameMatrix_comp, ← spatialFrameMatrix_smul]
      simpa only [map_zero, add_zero] using h₂
    have he := hasDerivWithinAt_det_fin_three_mul h
    rw [Matrix.trace_smul, hA t ht, smul_zero, zero_mul] at he
    exact he
  have hinit : d r = 1 := by simp [d, hF₀]
  exact eq_of_has_deriv_right_eq (f' := fun _ => 0)
    (fun t ht => (hd t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t _ => hasDerivWithinAt_const t (Ici t) (1 : ℝ))
    (fun t ht => (hd t ht).continuousWithinAt) continuousOn_const hinit

end NavierStokes
