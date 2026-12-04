import HilbertBandSections

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Extend an orthogonal section projection by the identity on the
    orthogonal complement of a containing closed subspace. -/
noncomputable def hilbertSubspaceBandProjection (W U : Submodule ℝ E)
    [W.HasOrthogonalProjection] [U.HasOrthogonalProjection] : E →L[ℝ] E :=
  U.starProjection + (ContinuousLinearMap.id ℝ E - W.starProjection)

theorem hilbertSubspaceBandProjection_apply (W U : Submodule ℝ E)
    [W.HasOrthogonalProjection] [U.HasOrthogonalProjection] (x : E) :
    hilbertSubspaceBandProjection W U x = U.starProjection x + (x - W.starProjection x) := rfl

theorem hilbertSubspaceBandProjection_norm_le (W U : Submodule ℝ E)
    [W.HasOrthogonalProjection] [U.HasOrthogonalProjection] :
    ‖hilbertSubspaceBandProjection W U‖ ≤ 3 := by
  have h₁ := U.starProjection_norm_le
  have h₂ := W.starProjection_norm_le
  have h₃ : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h₄ := norm_sub_le (ContinuousLinearMap.id ℝ E) W.starProjection
  have h₅ := norm_add_le U.starProjection (ContinuousLinearMap.id ℝ E - W.starProjection)
  change ‖U.starProjection + (ContinuousLinearMap.id ℝ E - W.starProjection)‖ ≤ 3
  linarith only [h₁, h₂, h₃, h₄, h₅]

theorem hilbertSubspaceBandProjection_adjoint (W U : Submodule ℝ E)
    [W.HasOrthogonalProjection] [U.HasOrthogonalProjection] :
    (hilbertSubspaceBandProjection W U).adjoint = hilbertSubspaceBandProjection W U := by
  have hW : W.starProjection.adjoint = W.starProjection := W.starProjection_isSymmetric.clm_adjoint_eq
  have hU : U.starProjection.adjoint = U.starProjection := U.starProjection_isSymmetric.clm_adjoint_eq
  simp only [hilbertSubspaceBandProjection, map_add, map_sub, ContinuousLinearMap.adjoint_id, hU, hW]

theorem hilbertSubspaceBandProjection_on_band (W U : Submodule ℝ E)
    [W.HasOrthogonalProjection] [U.HasOrthogonalProjection] {x : E} (hx : x ∈ W) :
    hilbertSubspaceBandProjection W U x = U.starProjection x := by
  have hW : W.starProjection x = x := (Submodule.starProjection_eq_self_iff).2 hx
  simp only [hilbertSubspaceBandProjection_apply, hW, sub_self, add_zero]

theorem hilbertSubspaceBandProjection_idempotent (W U : Submodule ℝ E)
    [W.HasOrthogonalProjection] [U.HasOrthogonalProjection] (hle : U ≤ W) (x : E) :
    hilbertSubspaceBandProjection W U (hilbertSubspaceBandProjection W U x) =
      hilbertSubspaceBandProjection W U x := by
  let P := U.starProjection
  let L := W.starProjection
  have hPL (v : E) : P (L v) = P v :=
    congrArg (fun T : E →L[ℝ] E => T v) (Submodule.starProjection_comp_starProjection_of_le hle)
  have hLP (v : E) : L (P v) = P v :=
    (Submodule.starProjection_eq_self_iff).2 (hle (U.starProjection_apply_mem v))
  have hPP (v : E) : P (P v) = P v := (Submodule.starProjection_eq_self_iff).2 (U.starProjection_apply_mem v)
  have hLL (v : E) : L (L v) = L v := (Submodule.starProjection_eq_self_iff).2 (W.starProjection_apply_mem v)
  change P (P x + (x - L x)) + (P x + (x - L x) - L (P x + (x - L x))) =
    P x + (x - L x)
  simp only [map_add, map_sub, hPL, hLP, hPP, hLL]
  abel

end NavierStokes
