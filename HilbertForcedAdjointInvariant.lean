import HilbertForcedAdjointExistence
import HilbertBackwardInvariant

open Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A forced adjoint with forcing fixed by a commuting projection remains
    in that projection's range when its terminal datum is fixed there. -/
theorem hilbert_forcedAdjoint_fixed_of_commute
    {a b : ℝ} (hab : a ≤ b) (Q : E →L[ℝ] E)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hcomm : ∀ t ∈ Icc a b, ∀ x, Q ((A t).adjoint x) = (A t).adjoint (Q x))
    (g z : ℝ → E) (hgfix : ∀ t ∈ Icc a b, Q (g t) = g t)
    (hterm : z b = 0)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t) :
    ∀ t ∈ Icc a b, Q (z t) = z t := by
  let v (t : ℝ) := z t - Q (z t)
  have hv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt v ((A t).adjoint (v t)) (Icc a b) t := by
    have h := (hz t ht).sub (Q.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht))
    refine h.congr_deriv ?_
    simp only [v, map_sub, hcomm t ht, hgfix t ht]
    abel
  have hvterm : v b = 0 := by simp only [v, hterm, map_zero, sub_self]
  have hfixed := hilbert_backward_adjoint_fixed_of_commute hab (0 : E →L[ℝ] E) A hA
    (by intro t ht x; simp) v 0 (by simp) hvterm hv
  intro t ht
  have hzero : v t = 0 := by simpa using (hfixed t ht).symm
  exact (sub_eq_zero.mp hzero).symm

/-- Continuous forcing in a closed projected channel has a continuum
    zero-terminal adjoint which remains in that channel. -/
theorem exists_backward_forced_projected_hilbert_adjoint
    {a b : ℝ} (hab : a ≤ b) (Q : E →L[ℝ] E)
    (A : ℝ → E →L[ℝ] E) (g : ℝ → E)
    (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hcomm : ∀ t ∈ Icc a b, ∀ x, Q ((A t).adjoint x) = (A t).adjoint (Q x))
    (hgfix : ∀ t ∈ Icc a b, Q (g t) = g t) :
    ∃ z : ℝ → E, z b = 0 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, Q (z t) = z t := by
  obtain ⟨z, hterm, hz⟩ := exists_backward_forced_hilbert_adjoint hab A g hA hg
  exact ⟨z, hterm, hz, hilbert_forcedAdjoint_fixed_of_commute hab Q A hA hcomm g z hgfix hterm hz⟩

end NavierStokes
