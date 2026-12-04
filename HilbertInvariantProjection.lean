import HilbertBandSectionExistence

open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If an operator and its adjoint both preserve a closed subspace, its
    orthogonal projection commutes with that operator. -/
theorem starProjection_commutes_of_invariant
    (W : Submodule ℝ E) [W.HasOrthogonalProjection] (B : E →L[ℝ] E)
    (hB : ∀ x ∈ W, B x ∈ W) (hBadj : ∀ x ∈ W, B.adjoint x ∈ W) (x : E) :
    W.starProjection (B x) = B (W.starProjection x) := by
  let P := W.starProjection
  have hP (v : E) (hv : v ∈ W) (w : E) : ⟪v, P w⟫_ℝ = ⟪v, w⟫_ℝ := by
    have h := Submodule.inner_right_of_mem_orthogonal hv (Submodule.sub_starProjection_mem_orthogonal w)
    change ⟪v, w - P w⟫_ℝ = 0 at h
    rw [inner_sub_right] at h
    linarith only [h]
  have hBpair (v w : E) : ⟪v, B w⟫_ℝ = ⟪B.adjoint v, w⟫_ℝ := by
    calc
      _ = ⟪B w, v⟫_ℝ := real_inner_comm _ _
      _ = ⟪w, B.adjoint v⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right B w v).symm
      _ = _ := real_inner_comm _ _
  have hpair (v : E) (hv : v ∈ W) : ⟪v, P (B x)⟫_ℝ = ⟪v, B (P x)⟫_ℝ := by
    calc
      _ = ⟪v, B x⟫_ℝ := hP v hv _
      _ = ⟪B.adjoint v, x⟫_ℝ := hBpair _ _
      _ = ⟪B.adjoint v, P x⟫_ℝ := (hP _ (hBadj v hv) _).symm
      _ = _ := (hBpair _ _).symm
  let d := P (B x) - B (P x)
  have hd : d ∈ W := W.sub_mem (W.starProjection_apply_mem _) (hB _ (W.starProjection_apply_mem _))
  have hzero : ⟪d, d⟫_ℝ = 0 := by
    dsimp only [d]
    rw [inner_sub_right, hpair _ hd, sub_self]
  have hnorm : ‖d‖ = 0 := by
    rw [real_inner_self_eq_norm_sq] at hzero
    nlinarith [norm_nonneg d]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end NavierStokes
