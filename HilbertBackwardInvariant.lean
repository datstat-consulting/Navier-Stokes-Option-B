import HilbertPaddedGalerkinRange

open Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 4000000 in
/-- Commutation with a bounded adjoint preserves fixed terminal data.
    This uses boundedness on the interval, not a Euclidean coercivity estimate. -/
theorem hilbert_backward_adjoint_fixed_of_commute
    {a b : ℝ} (hab : a ≤ b) (Q : E →L[ℝ] E)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hcomm : ∀ t ∈ Icc a b, ∀ x, Q ((A t).adjoint x) = (A t).adjoint (Q x))
    (z : ℝ → E) (φ : E) (hφ : Q φ = φ) (hterm : z b = φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, Q (z t) = z t := by
  let v (t : ℝ) := z t - Q (z t)
  have hv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt v ((A t).adjoint (v t)) (Icc a b) t := by
    have h := (hz t ht).sub (Q.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht))
    simpa only [v, map_sub, hcomm t ht] using h
  have hvterm : v b = 0 := by simp only [v, hterm, hφ, sub_self]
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
      HasDerivWithinAt (fun s => v (b - s)) (-((A (b - t)).adjoint (v (b - t))))
        (Icc 0 (b - a)) t := by
    have hclock : HasDerivAt (fun s : ℝ => b - s) (-1) t := by
      simpa using (hasDerivAt_const t b).sub (hasDerivAt_id t)
    have h := (hv (b - t) (hback ht)).scomp t hclock.hasDerivWithinAt hback
    simpa only [neg_one_smul, Function.comp_apply] using h
  have hgrowth (t : ℝ) (ht : t ∈ Icc 0 (b - a)) :
      ⟪v (b - t), -((A (b - t)).adjoint (v (b - t)))⟫_ℝ ≤ M * ‖v (b - t)‖ ^ 2 := by
    calc
      _ ≤ ‖v (b - t)‖ * ‖-((A (b - t)).adjoint (v (b - t)))‖ := real_inner_le_norm _ _
      _ ≤ ‖v (b - t)‖ * (M * ‖v (b - t)‖) := by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_left
          (((A (b - t)).adjoint.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hnorm (b - t) (hback ht)) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  intro t ht
  have h := norm_le_exp_of_hasDerivWithinAt_growth hT hreverse hgrowth (b - t) (hforward ht)
  have hvzero : v t = 0 := by
    apply norm_eq_zero.mp
    have h' : ‖v t‖ ≤ 0 := by simpa only [sub_sub_cancel, sub_zero, hvterm, norm_zero, mul_zero] using h
    exact le_antisymm h' (norm_nonneg _)
  exact (sub_eq_zero.mp hvzero).symm

set_option maxHeartbeats 4000000 in
/-- A bounded continuous operator family has a backward adjoint evolution
    without assuming that its symmetric part is coercive. -/
theorem exists_backward_hilbert_linear
    {a b : ℝ} (hab : a ≤ b) (A : ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc a b)) (φ : E) :
    ∃ z : ℝ → E, z b = φ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t := by
  let D (t : ℝ) := -(A (b - t)).adjoint
  have hT : 0 ≤ b - a := sub_nonneg.mpr hab
  have hback : MapsTo (fun t : ℝ => b - t) (Icc 0 (b - a)) (Icc a b) := by
    intro t ht
    exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hforward : MapsTo (fun t : ℝ => b - t) (Icc a b) (Icc 0 (b - a)) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩
  have hD : ContinuousOn D (Icc 0 (b - a)) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hA.comp (continuous_const.sub continuous_id).continuousOn hback)).neg
  obtain ⟨y, hy₀, hy⟩ := exists_forward_hilbert_linear hT D hD φ
  refine ⟨fun t => y (b - t), by simpa only [sub_self] using hy₀, ?_⟩
  intro t ht
  have hclock : HasDerivAt (fun s : ℝ => b - s) (-1) t := by
    simpa using (hasDerivAt_const t b).sub (hasDerivAt_id t)
  have h := (hy (b - t) (hforward ht)).scomp t hclock.hasDerivWithinAt hforward
  simpa only [D, ContinuousLinearMap.neg_apply, neg_one_smul, neg_neg, sub_sub_cancel, Function.comp_apply] using h

/-- Compression makes the adjoint preserve the projected terminal packet,
    even when coercivity is available only in a moving metric. -/
theorem exists_backward_padded_hilbert_adjoint
    {a b : ℝ} (hab : a ≤ b) (Q : E →L[ℝ] E)
    (hQadj : Q.adjoint = Q) (hQidem : ∀ x, Q (Q x) = Q x)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b)) (κ : ℝ)
    (φ : E) (hφ : Q φ = φ) :
    ∃ z : ℝ → E, z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z
        ((hilbertPaddedGalerkinOperator Q (A t) κ).adjoint (z t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, Q (z t) = z t := by
  let B (t : ℝ) := hilbertPaddedGalerkinOperator Q (A t) κ
  have hB : ContinuousOn B (Icc a b) :=
    (continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)).add continuousOn_const
  obtain ⟨z, hterm, hz⟩ := exists_backward_hilbert_linear hab B hB φ
  refine ⟨z, hterm, hz, ?_⟩
  apply hilbert_backward_adjoint_fixed_of_commute hab Q B hB ?_ z φ hφ hterm hz
  intro t _ x
  exact hilbertPaddedGalerkinOperator_adjoint_commute Q (A t) κ hQadj hQidem x

end NavierStokes
