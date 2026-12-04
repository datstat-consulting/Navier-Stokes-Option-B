import AffineProjectedBesselDiffusion

open scoped InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The inverse-frame diffusion directions control the original Fourier
    frequency, with the loss given by the forward-frame norm. -/
theorem norm_sq_le_affineDiffusion_directions (A : V ≃L[ℝ] V) (ξ : V) :
    ‖ξ‖ ^ 2 ≤ ‖A.toContinuousLinearMap‖ ^ 2 *
      ∑ i : Fin 3, ⟪ξ, A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫_ℝ ^ 2 := by
  let D := A.symm.toContinuousLinearMap.adjoint
  have hcomp : A.toContinuousLinearMap.adjoint (D ξ) = ξ := by
    have h : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ V := by
      apply ContinuousLinearMap.ext
      intro v
      exact A.symm_apply_apply v
    have ha := congrArg (fun L : V →L[ℝ] V => L.adjoint ξ) h
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, D] using ha
  have hbound : ‖ξ‖ ≤ ‖A.toContinuousLinearMap‖ * ‖D ξ‖ := by
    have h := A.toContinuousLinearMap.adjoint.le_opNorm (D ξ)
    rw [hcomp, ContinuousLinearMap.adjoint.norm_map] at h
    exact h
  have hcoord (i : Fin 3) :
      ⟪ξ, A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫_ℝ = (D ξ) i := by
    have h := ContinuousLinearMap.adjoint_inner_right A.symm.toContinuousLinearMap
      (EuclideanSpace.basisFun (Fin 3) ℝ i) ξ
    calc
      _ = ⟪A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i), ξ⟫_ℝ := real_inner_comm _ _
      _ = ⟪EuclideanSpace.basisFun (Fin 3) ℝ i, D ξ⟫_ℝ := h.symm
      _ = _ := by
        simpa only [EuclideanSpace.basisFun_apply, map_one, one_mul] using
          (EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 (D ξ))
  have hsum : (∑ i : Fin 3, ⟪ξ, A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫_ℝ ^ 2) =
      ‖D ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  rw [hsum, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

/-- On a band outside radius `r`, ellipticity of the affine diffusion
    symbol has an explicit lower bound uniform over a bounded frame. -/
theorem affineMetricDiffusionSymbol_annular_gap (A : V ≃L[ℝ] V) (ξ : V)
    {r E : ℝ} (hr : 0 ≤ r) (hE : ‖A.toContinuousLinearMap‖ ≤ E)
    (hξ : r ≤ ‖ξ‖) :
    (2 * Real.pi) ^ 2 * r ^ 2 ≤ E ^ 2 * (-affineMetricDiffusionSymbol A ξ) := by
  have hfreq : r ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hr hξ 2
  have hframe : ‖A.toContinuousLinearMap‖ ^ 2 ≤ E ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hE 2
  have hsum : 0 ≤ ∑ i : Fin 3,
      ⟪ξ, A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫_ℝ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdir := (hfreq.trans (norm_sq_le_affineDiffusion_directions A ξ)).trans
    (mul_le_mul_of_nonneg_right hframe hsum)
  have hp := mul_le_mul_of_nonneg_left hdir (sq_nonneg (2 * Real.pi))
  simpa only [affineMetricDiffusionSymbol, neg_neg] using (show
    (2 * Real.pi) ^ 2 * r ^ 2 ≤
      E ^ 2 * ((2 * Real.pi) ^ 2 * ∑ i : Fin 3,
        ⟪ξ, A.symm (EuclideanSpace.basisFun (Fin 3) ℝ i)⟫_ℝ ^ 2) from
    hp.trans_eq (by ring))

/-- A fixed inner radius and frame bound give a uniform positive
    diffusion gap after multiplying by the viscosity. -/
theorem affineMetricDiffusionSymbol_coercive_on_annulus
    (A : V ≃L[ℝ] V) (ξ : V) {r E ν κ : ℝ}
    (hr : 0 ≤ r) (hE : 0 < E) (hframe : ‖A.toContinuousLinearMap‖ ≤ E)
    (hν : 0 ≤ ν) (hξ : r ≤ ‖ξ‖)
    (hbudget : κ * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2)) :
    κ ≤ ν * (-affineMetricDiffusionSymbol A ξ) := by
  have hgap := affineMetricDiffusionSymbol_annular_gap A ξ hr hframe hξ
  have hscaled := mul_le_mul_of_nonneg_left hgap hν
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hE)
  calc
    E ^ 2 * κ = κ * E ^ 2 := by ring
    _ ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2) := hbudget
    _ ≤ ν * (E ^ 2 * (-affineMetricDiffusionSymbol A ξ)) := hscaled
    _ = E ^ 2 * (ν * (-affineMetricDiffusionSymbol A ξ)) := by ring

end NavierStokes
