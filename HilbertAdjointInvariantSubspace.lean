import HilbertPaddedGalerkinTerminal

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3000000 in
/-- A coercive backward adjoint whose generator preserves a closed
    subspace remains in that subspace when its terminal packet does. -/
theorem hilbert_adjoint_mem_invariant_subspace
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (B : ℝ → E →L[ℝ] E)
    (hcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, B t x⟫_ℝ)
    (hinvariant : ∀ t ∈ Icc a b, ∀ x ∈ W, (B t).adjoint x ∈ W)
    (w : ℝ → E) (φ : E) (hφ : φ ∈ W) (hterm : w b = φ)
    (hw : ∀ t ∈ Icc a b, HasDerivWithinAt w ((B t).adjoint (w t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, w t ∈ W := by
  let P := W.starProjection
  let v (t : ℝ) := w t - P (w t)
  have hvW (t : ℝ) : v t ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal (w t)
  have hvder (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt v ((B t).adjoint (w t) - P ((B t).adjoint (w t))) (Icc a b) t := by
    have hP := P.hasFDerivAt.comp_hasDerivWithinAt t (hw t ht)
    exact (hw t ht).sub hP
  have hvc : ContinuousOn v (Icc a b) := fun t ht => (hvder t ht).continuousWithinAt
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      0 ≤ ⟪v t, (B t).adjoint (w t) - P ((B t).adjoint (w t))⟫_ℝ := by
    have hp (x : E) : ⟪v t, P x⟫_ℝ = 0 := by
      have h := Submodule.inner_right_of_mem_orthogonal (W.starProjection_apply_mem x) (hvW t)
      simpa only [real_inner_comm] using h
    have hPw : P (w t) ∈ W := W.starProjection_apply_mem _
    have hBp : (B t).adjoint (P (w t)) ∈ W := hinvariant t ht _ hPw
    have hcross : ⟪v t, (B t).adjoint (P (w t))⟫_ℝ = 0 := by
      have h := Submodule.inner_right_of_mem_orthogonal hBp (hvW t)
      simpa only [real_inner_comm] using h
    have hdecomp : w t = v t + P (w t) := by dsimp only [v]; abel
    have heq : ⟪v t, (B t).adjoint (w t) - P ((B t).adjoint (w t))⟫_ℝ =
        ⟪v t, B t (v t)⟫_ℝ := by
      rw [inner_sub_right, hp, sub_zero, hdecomp, map_add, inner_add_right, hcross, add_zero,
        ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    rw [heq]
    exact (mul_nonneg hκ (sq_nonneg _)).trans (hcoercive t ht (v t))
  have hmono : MonotoneOn (fun t => ‖v t‖ ^ 2) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (hvc.norm.pow 2)
      (f' := fun t => 2 * ⟪v t, (B t).adjoint (w t) - P ((B t).adjoint (w t))⟫_ℝ) ?_ ?_
    · intro t ht
      exact ((hvder t (interior_subset ht)).norm_sq).mono interior_subset
    · intro t ht
      exact mul_nonneg (by norm_num) (hpoint t (interior_subset ht))
  have hvb : v b = 0 := by
    dsimp only [v, P]
    rw [hterm, (Submodule.starProjection_eq_self_iff).2 hφ, sub_self]
  intro t ht
  have hs : ‖v t‖ ^ 2 ≤ 0 := by
    have h := hmono ht (right_mem_Icc.mpr hab) ht.2
    simpa only [hvb, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using h
  have hvzero : v t = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (v t)]
  exact (Submodule.starProjection_eq_self_iff).1 (sub_eq_zero.mp hvzero).symm

end NavierStokes
