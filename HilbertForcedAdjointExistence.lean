import HilbertLinearEvolution
import AnnularLinearEvolution
import Mathlib.Analysis.InnerProductSpace.ProdL2

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 6000000 in
/-- A continuous affine Hilbert-space equation is solved by adjoining a
    constant scalar coordinate and solving a homogeneous equation. -/
theorem exists_forward_hilbert_affine_linear [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) (D : ℝ → E →L[ℝ] E) (g : ℝ → E)
    (hD : ContinuousOn D (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) (x : E) :
    ∃ y : ℝ → E, y 0 = x ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (D t (y t) + g t) (Icc 0 T) t) := by
  let H := WithLp 2 (E × ℝ)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let fst : H →L[ℝ] E := (ContinuousLinearMap.fst ℝ E ℝ).comp e.toContinuousLinearMap
  let snd : H →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E ℝ).comp e.toContinuousLinearMap
  let inl : E →L[ℝ] H := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let L (t : ℝ) : H →L[ℝ] H := inl.comp
    ((D t).comp fst + (ContinuousLinearMap.smulRightL ℝ H E snd) (g t))
  have hL : ContinuousOn L (Icc 0 T) := by
    exact continuousOn_const.clm_comp ((hD.clm_comp continuousOn_const).add
      ((ContinuousLinearMap.smulRightL ℝ H E snd).continuous.comp_continuousOn hg))
  have hfst (t : ℝ) (v : H) : fst (L t v) = D t (fst v) + snd v • g t := by
    change (e (e.symm (D t (fst v) + snd v • g t, 0))).1 = _
    simp only [ContinuousLinearEquiv.apply_symm_apply, Prod.fst]
  have hsnd (t : ℝ) (v : H) : snd (L t v) = 0 := by
    change (e (e.symm (D t (fst v) + snd v • g t, 0))).2 = 0
    simp only [ContinuousLinearEquiv.apply_symm_apply, Prod.snd]
  let v₀ : H := e.symm (x, 1)
  obtain ⟨v, hv₀, hv⟩ := exists_forward_hilbert_linear hT L hL v₀
  have hsndder (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun t => snd (v t) - 1) 0 (Icc 0 T) t := by
    have h := (snd.hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)).sub_const 1
    simpa only [hsnd] using h
  have hsndone (t : ℝ) (ht : t ∈ Icc 0 T) : snd (v t) = 1 := by
    have h := norm_le_exp_of_hasDerivWithinAt_dissipative hT (fun _ : ℝ => (0 : ℝ →L[ℝ] ℝ))
      (κ := 0) (by simp) hsndder t ht
    have hzero : snd (v 0) - 1 = 0 := by
      rw [hv₀]
      change (e (e.symm (x, 1))).2 - 1 = 0
      simp only [ContinuousLinearEquiv.apply_symm_apply, Prod.snd, sub_self]
    rw [hzero, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  refine ⟨fun t => fst (v t), ?_, ?_⟩
  · change fst (v 0) = x
    rw [hv₀]
    change (e (e.symm (x, 1))).1 = x
    simp only [ContinuousLinearEquiv.apply_symm_apply, Prod.fst]
  · intro t ht
    have h := fst.hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)
    simpa only [hfst, hsndone t ht, one_smul] using h

set_option maxHeartbeats 6000000 in
/-- A continuous forcing admits a backward Hilbert-space adjoint with zero terminal data. -/
theorem exists_backward_forced_hilbert_adjoint [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) (A : ℝ → E →L[ℝ] E) (g : ℝ → E)
    (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∃ z : ℝ → E, z b = 0 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t) := by
  let D (t : ℝ) := -(A (b - t)).adjoint
  let f (t : ℝ) := g (b - t)
  have hT : 0 ≤ b - a := sub_nonneg.mpr hab
  have hback : MapsTo (fun t : ℝ => b - t) (Icc 0 (b - a)) (Icc a b) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hforward : MapsTo (fun t : ℝ => b - t) (Icc a b) (Icc 0 (b - a)) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩
  have hD : ContinuousOn D (Icc 0 (b - a)) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hA.comp (continuous_const.sub continuous_id).continuousOn hback)).neg
  have hf : ContinuousOn f (Icc 0 (b - a)) :=
    hg.comp (continuous_const.sub continuous_id).continuousOn hback
  obtain ⟨y, hy₀, hy⟩ := exists_forward_hilbert_affine_linear hT D f hD hf 0
  refine ⟨fun t => y (b - t), by simpa only [sub_self] using hy₀, ?_⟩
  intro t ht
  have hclock : HasDerivAt (fun s : ℝ => b - s) (-1) t := by
    simpa using (hasDerivAt_const t b).sub (hasDerivAt_id t)
  have h := (hy (b - t) (hforward ht)).scomp t hclock.hasDerivWithinAt hforward
  simp only [D, f, ContinuousLinearMap.neg_apply, neg_one_smul, Function.comp_apply] at h
  rw [show b - (b - t) = t by ring] at h
  simpa only [neg_add, neg_neg, sub_eq_add_neg] using h

end NavierStokes
