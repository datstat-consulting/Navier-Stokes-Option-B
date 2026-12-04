import HilbertForcedAdjointInvariant

open Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 6000000 in
/-- A bounded forced adjoint stays in a closed invariant subspace even
    when the generator does not commute with its orthogonal projection. -/
theorem hilbert_forcedAdjoint_mem_invariant_subspace
    {a b : ℝ} (hab : a ≤ b) (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hAinv : ∀ t ∈ Icc a b, ∀ x ∈ W, (A t).adjoint x ∈ W)
    (g z : ℝ → E) (hg : ∀ t ∈ Icc a b, g t ∈ W)
    (hterm : z b = 0)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t) :
    ∀ t ∈ Icc a b, z t ∈ W := by
  let P := W.starProjection
  let R := ContinuousLinearMap.id ℝ E - P
  let B (t : ℝ) := R.comp ((A t).adjoint)
  let v (t : ℝ) := z t - P (z t)
  have hB : ContinuousOn B (Icc a b) := continuousOn_const.clm_comp
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hA)
  have hBa : ContinuousOn (fun t => (B t).adjoint) (Icc a b) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hB
  have hv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt v ((B t) (v t)) (Icc a b) t := by
    have hPz := W.starProjection_apply_mem (z t)
    have hAproj := (Submodule.starProjection_eq_self_iff).2 (hAinv t ht (P (z t)) hPz)
    have hgproj := (Submodule.starProjection_eq_self_iff).2 (hg t ht)
    change P ((A t).adjoint (P (z t))) = (A t).adjoint (P (z t)) at hAproj
    change P (g t) = g t at hgproj
    have h := (hz t ht).sub (P.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht))
    refine h.congr_deriv ?_
    dsimp only [B, R, v, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply]
    simp only [map_sub, hgproj, hAproj]
    abel
  have hvterm : v b = 0 := by simp only [v, hterm, map_zero, sub_self]
  have hzero : ∀ t ∈ Icc a b, v t = 0 := by
    have hfix := hilbert_backward_adjoint_fixed_of_commute hab (0 : E →L[ℝ] E)
      (fun t => (B t).adjoint) hBa (by intro t ht x; simp) v 0 (by simp) hvterm
      (by intro t ht; simpa only [ContinuousLinearMap.adjoint_adjoint] using hv t ht)
    intro t ht
    simpa using (hfix t ht).symm
  intro t ht
  apply (Submodule.starProjection_eq_self_iff).1
  exact (sub_eq_zero.mp (hzero t ht)).symm

/-- A continuous forcing in an invariant closed channel admits a forced
    backward adjoint whose whole trajectory stays in that channel. -/
theorem exists_backward_forced_invariant_hilbert_adjoint
    {a b : ℝ} (hab : a ≤ b) (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (A : ℝ → E →L[ℝ] E) (g : ℝ → E)
    (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hAinv : ∀ t ∈ Icc a b, ∀ x ∈ W, (A t).adjoint x ∈ W)
    (hgW : ∀ t ∈ Icc a b, g t ∈ W) :
    ∃ z : ℝ → E, z b = 0 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, z t ∈ W := by
  obtain ⟨z, hterm, hz⟩ := exists_backward_forced_hilbert_adjoint hab A g hA hg
  exact ⟨z, hterm, hz, hilbert_forcedAdjoint_mem_invariant_subspace hab W A hA hAinv g z hgW hterm hz⟩

end NavierStokes
