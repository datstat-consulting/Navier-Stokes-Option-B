import HilbertBackwardInvariant

open Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 4000000 in
/-- A bounded backward adjoint stays in an invariant closed subspace.
    No coercivity or invariance of the orthogonal complement is required. -/
theorem hilbert_backward_adjoint_mem_subspace
    {a b : ℝ} (hab : a ≤ b) (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hAW : ∀ t ∈ Icc a b, ∀ x ∈ W, (A t).adjoint x ∈ W)
    (z : ℝ → E) (φ : E) (hφ : φ ∈ W) (hterm : z b = φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, z t ∈ W := by
  let P := W.starProjection
  let v (t : ℝ) := z t - P (z t)
  have hv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt v ((A t).adjoint (v t) - P ((A t).adjoint (v t))) (Icc a b) t := by
    have h := (hz t ht).sub (P.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht))
    have hfix : P ((A t).adjoint (P (z t))) = (A t).adjoint (P (z t)) :=
      (Submodule.starProjection_eq_self_iff).2 (hAW t ht _ (W.starProjection_apply_mem _))
    have heq : (A t).adjoint (z t) - P ((A t).adjoint (z t)) =
        (A t).adjoint (v t) - P ((A t).adjoint (v t)) := by
      dsimp only [v]
      simp only [map_sub, hfix]
      abel
    exact h.congr_deriv heq
  have hvterm : v b = 0 := by
    dsimp only [v, P]
    rw [hterm, (Submodule.starProjection_eq_self_iff).2 hφ, sub_self]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hnorm (t : ℝ) (ht : t ∈ Icc a b) : ‖(A t).adjoint‖ ≤ M := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (hC t ht).trans (le_max_left _ _)
  have hT : 0 ≤ b - a := sub_nonneg.mpr hab
  have hback : MapsTo (fun t : ℝ => b - t) (Icc 0 (b - a)) (Icc a b) := by
    intro t ht
    exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hforward : MapsTo (fun t : ℝ => b - t) (Icc a b) (Icc 0 (b - a)) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩
  have hreverse (t : ℝ) (ht : t ∈ Icc 0 (b - a)) :
      HasDerivWithinAt (fun s => v (b - s))
        (-((A (b - t)).adjoint (v (b - t)) - P ((A (b - t)).adjoint (v (b - t)))))
        (Icc 0 (b - a)) t := by
    have hclock : HasDerivAt (fun s : ℝ => b - s) (-1) t := by
      simpa using (hasDerivAt_const t b).sub (hasDerivAt_id t)
    have h := (hv (b - t) (hback ht)).scomp t hclock.hasDerivWithinAt hback
    simpa only [neg_one_smul, Function.comp_apply] using h
  have hgrowth (t : ℝ) (ht : t ∈ Icc 0 (b - a)) :
      ⟪v (b - t), -((A (b - t)).adjoint (v (b - t)) - P ((A (b - t)).adjoint (v (b - t))))⟫_ℝ ≤
        (2 * M) * ‖v (b - t)‖ ^ 2 := by
    let w := (A (b - t)).adjoint (v (b - t))
    have hw : ‖w‖ ≤ M * ‖v (b - t)‖ :=
      ((A (b - t)).adjoint.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hnorm (b - t) (hback ht)) (norm_nonneg _))
    have hp : ‖P w‖ ≤ ‖w‖ := W.norm_starProjection_apply_le w
    calc
      _ ≤ ‖v (b - t)‖ * ‖-(w - P w)‖ := real_inner_le_norm _ _
      _ ≤ ‖v (b - t)‖ * (2 * ‖w‖) := by
        rw [norm_neg]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (norm_sub_le w (P w)).trans (by linarith only [hp])
      _ ≤ ‖v (b - t)‖ * (2 * (M * ‖v (b - t)‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) (norm_nonneg _)
      _ = _ := by ring
  intro t ht
  have h := norm_le_exp_of_hasDerivWithinAt_growth hT hreverse hgrowth (b - t) (hforward ht)
  have hvzero : v t = 0 := by
    apply norm_eq_zero.mp
    have h' : ‖v t‖ ≤ 0 := by simpa only [sub_sub_cancel, sub_zero, hvterm, norm_zero, mul_zero] using h
    exact le_antisymm h' (norm_nonneg _)
  exact (Submodule.starProjection_eq_self_iff).1 (sub_eq_zero.mp hvzero).symm

end NavierStokes
