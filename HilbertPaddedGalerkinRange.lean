import HilbertPaddedGalerkinInvariant

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An orthogonal section projection commutes with the adjoint of its
    padded Galerkin compression. -/
theorem hilbertPaddedGalerkinOperator_adjoint_commute
    (Q A : E →L[ℝ] E) (κ : ℝ) (hQadj : Q.adjoint = Q)
    (hQidem : ∀ x, Q (Q x) = Q x) (v : E) :
    Q ((hilbertPaddedGalerkinOperator Q A κ).adjoint v) =
      (hilbertPaddedGalerkinOperator Q A κ).adjoint (Q v) := by
  rw [hilbertPaddedGalerkinOperator_adjoint_apply Q A κ hQadj v,
    hilbertPaddedGalerkinOperator_adjoint_apply Q A κ hQadj (Q v)]
  simp only [map_add, map_smul, map_sub, hQidem, sub_self, smul_zero, add_zero]

set_option maxHeartbeats 3000000 in
/-- A padded adjoint with projected terminal data remains fixed by
    the section projection throughout its backward interval. -/
theorem hilbert_padded_adjoint_fixed_by_projection
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    (Q : E →L[ℝ] E) (hQadj : Q.adjoint = Q) (hQidem : ∀ x, Q (Q x) = Q x)
    (A : ℝ → E →L[ℝ] E)
    (hAcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ)
    (w : ℝ → E) (φ : E) (hterm : w b = Q φ)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w
      ((hilbertPaddedGalerkinOperator Q (A t) κ).adjoint (w t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, Q (w t) = w t := by
  have hQid : IsIdempotentElem Q := by
    change Q * Q = Q
    ext x
    exact hQidem x
  let W := Q.range
  letI : W.HasOrthogonalProjection :=
    ContinuousLinearMap.IsIdempotentElem.hasOrthogonalProjection_range hQid
  let B (t : ℝ) := hilbertPaddedGalerkinOperator Q (A t) κ
  have hBcoercive (t : ℝ) (ht : t ∈ Icc a b) (x : E) : κ * ‖x‖ ^ 2 ≤ ⟪x, B t x⟫_ℝ :=
    hilbertPaddedGalerkinOperator_coercive Q (A t) κ hQadj hQidem (hAcoercive t ht) x
  have hBW (t : ℝ) (_ht : t ∈ Icc a b) (x : E) (hx : x ∈ W) : (B t).adjoint x ∈ W := by
    obtain ⟨v, rfl⟩ := hx
    exact ⟨(B t).adjoint v, hilbertPaddedGalerkinOperator_adjoint_commute Q (A t) κ hQadj hQidem v⟩
  have htermW : Q φ ∈ W := ⟨φ, rfl⟩
  have hmem := hilbert_adjoint_mem_invariant_subspace hab hκ W B hBcoercive hBW
    w (Q φ) htermW hterm hw
  intro t ht
  obtain ⟨v, hv⟩ := hmem t ht
  rw [← hv]
  exact hQidem v

end NavierStokes
