import AnnularAdjoint

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 4000000 in
/-- A continuous family of linear operators has a forward solution on a
    compact interval, without a dissipativity assumption. -/
theorem exists_forward_bounded_linear [CompleteSpace E] [FiniteDimensional ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (C : ℝ → E →L[ℝ] E) (hC : ContinuousOn C (Icc 0 T)) (x : E) :
    ∃ y : ℝ → E, y 0 = x ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt y (C t (y t)) (Icc 0 T) t) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
  let L := max M 0
  have hL : 0 ≤ L := le_max_right _ _
  have hCbound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖C t‖ ≤ L := (hM t ht).trans (le_max_left _ _)
  have hback : MapsTo (fun t : ℝ => T - t) (Icc 0 T) (Icc 0 T) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  let A (t : ℝ) := L • ContinuousLinearMap.id ℝ E - (C (T - t)).adjoint
  have hA : ContinuousOn A (Icc 0 T) :=
    continuousOn_const.sub (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hC.comp (continuous_const.sub continuous_id).continuousOn hback))
  have hcoercive (t : ℝ) (ht : t ∈ Icc 0 T) (v : E) : 0 * ‖v‖ ^ 2 ≤ ⟪v, A t v⟫_ℝ := by
    have hD (v : E) : L * ‖v‖ ^ 2 ≤ ⟪v, (L • ContinuousLinearMap.id ℝ E) v⟫_ℝ := by
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq, le_refl]
    have hS : ‖- (C (T - t)).adjoint‖ ≤ L := by
      rw [norm_neg, ContinuousLinearMap.adjoint.norm_map]
      exact hCbound (T - t) (hback ht)
    have h := annular_coercivity_of_small_perturbation (L • ContinuousLinearMap.id ℝ E)
      (-(C (T - t)).adjoint) hD hS v
    simpa only [sub_self, zero_mul, A, sub_eq_add_neg] using h
  obtain ⟨z, hterm, hz, _⟩ := exists_backward_annular_adjoint hT (show (0 : ℝ) ≤ 0 from le_rfl)
    A hA hcoercive x
  have hAdj (t : ℝ) (v : E) : (A t).adjoint v = L • v - C (T - t) v := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪v, L • w - (C (T - t)).adjoint w⟫_ℝ = ⟪L • v - C (T - t) v, w⟫_ℝ
    rw [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_right]
  let y (t : ℝ) := Real.exp (L * t) • z (T - t)
  refine ⟨y, ?_, ?_⟩
  · simpa only [y, mul_zero, Real.exp_zero, one_smul, sub_zero] using hterm
  · intro t ht
    have hclock : HasDerivAt (fun s : ℝ => T - s) (-1) t := by
      simpa using (hasDerivAt_const t T).sub (hasDerivAt_id t)
    have hz' := (hz (T - t) (hback ht)).scomp t hclock.hasDerivWithinAt hback
    have hz'' : HasDerivWithinAt (fun s => z (T - s))
        (-(L • z (T - t) - C t (z (T - t)))) (Icc 0 T) t := by
      simpa only [hAdj, neg_one_smul, sub_sub_cancel, Function.comp_apply] using hz'
    have hexp : HasDerivWithinAt (fun s : ℝ => Real.exp (L * s))
        (Real.exp (L * t) * L) (Icc 0 T) t := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id t).const_mul L).exp).hasDerivWithinAt
    have hy := hexp.smul hz''
    change HasDerivWithinAt y (C t (y t)) (Icc 0 T) t
    refine hy.congr_deriv ?_
    simp only [y, map_smul, smul_neg, smul_sub, mul_smul]
    module

end NavierStokes
