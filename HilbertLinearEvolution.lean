import HilbertBallRetraction
import AnnularAdjoint

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An inner-product growth bound controls the norm of a differentiable
    Hilbert-space trajectory. -/
theorem norm_le_exp_of_hasDerivWithinAt_growth {T M : ℝ} (hT : 0 ≤ T)
    {y f : ℝ → E}
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t) (Icc 0 T) t)
    (hgrowth : ∀ t ∈ Icc 0 T, ⟪y t, f t⟫_ℝ ≤ M * ‖y t‖ ^ 2) :
    ∀ t ∈ Icc 0 T, ‖y t‖ ≤ Real.exp (M * t) * ‖y 0‖ := by
  let weight (t : ℝ) := Real.exp (-2 * M * t)
  have hw (t : ℝ) : HasDerivAt weight (Real.exp (-2 * M * t) * (-2 * M)) t := by
    simpa only [weight, id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-2 * M)).exp
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have henergy : AntitoneOn (fun t => weight t * ‖y t‖ ^ 2) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (by fun_prop)
      (f' := fun t => weight t * (-2 * M) * ‖y t‖ ^ 2 +
        weight t * (2 * ⟪y t, f t⟫_ℝ)) ?_ ?_
    · intro t ht
      exact (((hw t).hasDerivWithinAt).mul (hy t (interior_subset ht)).norm_sq).mono interior_subset
    · intro t ht
      have h := hgrowth t (interior_subset ht)
      have hw₀ : 0 ≤ weight t := Real.exp_nonneg _
      calc
        _ ≤ weight t * (-2 * M) * ‖y t‖ ^ 2 + weight t * (2 * (M * ‖y t‖ ^ 2)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) hw₀)
        _ = 0 := by ring
  intro t ht
  have h := henergy (show 0 ∈ Icc 0 T from ⟨le_rfl, hT⟩) ht ht.1
  change weight t * ‖y t‖ ^ 2 ≤ weight 0 * ‖y 0‖ ^ 2 at h
  have h₀ : weight 0 = 1 := by simp [weight]
  rw [h₀, one_mul] at h
  have hsq : ‖y t‖ ^ 2 ≤ Real.exp (2 * M * t) * ‖y 0‖ ^ 2 := by
    rw [show 2 * M * t = -(-2 * M * t) by ring, Real.exp_neg, ← div_eq_inv_mul]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [weight, mul_comm] using h)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  rw [mul_pow, pow_two (Real.exp _)]
  exact hsq.trans_eq (by rw [show 2 * M * t = M * t + M * t by ring, Real.exp_add])

set_option maxHeartbeats 4000000 in
/-- A continuous bounded-operator family has a forward solution on every
    compact interval in any real Hilbert space. -/
theorem exists_forward_hilbert_linear [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) (D : ℝ → E →L[ℝ] E) (hD : ContinuousOn D (Icc 0 T)) (x : E) :
    ∃ y : ℝ → E, y 0 = x ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt y (D t (y t)) (Icc 0 T) t := by
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  let M : ℝ≥0 := ⟨max m 0, le_max_right _ _⟩
  have hM (t : ℝ) (ht : t ∈ Icc 0 T) : ‖D t‖ ≤ M :=
    (hm t ht).trans (le_max_left _ _)
  let R := Real.exp ((M : ℝ) * T) * (‖x‖ + 1)
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨P, hPLip, hPbound, hPfix⟩ := exists_hilbert_ball_retraction (E := E) hR.le
  have hPzero : P 0 = 0 := hPfix 0 (by simpa only [norm_zero] using hR.le)
  have hPnorm (v : E) : ‖P v‖ ≤ ‖v‖ := by
    have h := hPLip.dist_le_mul v 0
    simpa only [hPzero, NNReal.coe_one, one_mul, dist_zero_right] using h
  let f (t : ℝ) (v : E) := D t (P v)
  let B : ℝ≥0 := ⟨R, hR.le⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT⟩⟩
  let L : ℝ≥0 := M * B
  let A : ℝ≥0 := L * ⟨T, hT⟩
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) (v : E) : ‖f t v‖ ≤ (L : ℝ) := by
    refine ((D t).le_opNorm (P v)).trans ?_
    change ‖D t‖ * ‖P v‖ ≤ (M : ℝ) * R
    exact mul_le_mul (hM t ht) (hPbound v) (norm_nonneg _) M.2
  have hLip (t : ℝ) (ht : t ∈ Icc 0 T) : LipschitzWith M (f t) := by
    apply ((D t).lipschitz.comp hPLip).weaken
    simpa only [mul_one] using (show ‖D t‖₊ ≤ M from hM t ht)
  have hPicard : IsPicardLindelof f t₀ x A 0 L M := by
    refine ⟨fun t ht => (hLip t ht).lipschitzOnWith, fun v _ => hD.clm_apply continuousOn_const,
      fun t ht v _ => hbound t ht v, ?_⟩
    change (L : ℝ) * max (T - 0) (0 - 0) ≤ (L : ℝ) * T - 0
    simp [max_eq_left hT]
  obtain ⟨y, h₀, hy⟩ := hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (show x ∈ Metric.closedBall x (↑(0 : ℝ≥0)) from by simp)
  change y 0 = x at h₀
  have hgrowth (t : ℝ) (ht : t ∈ Icc 0 T) :
      ⟪y t, f t (y t)⟫_ℝ ≤ (M : ℝ) * ‖y t‖ ^ 2 := by
    calc
      _ ≤ ‖y t‖ * ‖D t (P (y t))‖ := real_inner_le_norm _ _
      _ ≤ ‖y t‖ * ((M : ℝ) * ‖y t‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact ((D t).le_opNorm (P (y t))).trans
          (mul_le_mul (hM t ht) (hPnorm _) (norm_nonneg _) M.2)
      _ = _ := by ring
  have hybound := norm_le_exp_of_hasDerivWithinAt_growth hT hy hgrowth
  refine ⟨y, h₀, ?_⟩
  intro t ht
  have hyt : ‖y t‖ ≤ R := by
    calc
      ‖y t‖ ≤ Real.exp ((M : ℝ) * t) * ‖x‖ := by simpa only [h₀] using hybound t ht
      _ ≤ Real.exp ((M : ℝ) * T) * ‖x‖ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 M.2)) (norm_nonneg _)
      _ ≤ R := by dsimp only [R]; nlinarith [Real.exp_pos ((M : ℝ) * T)]
  exact (hy t ht).congr_deriv (by dsimp only [f]; rw [hPfix _ hyt])

end NavierStokes
