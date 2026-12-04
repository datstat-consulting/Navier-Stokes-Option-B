import HilbertPaddedGalerkinInvariant

open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A projected operator only needs a coercive estimate on its projected
    range. Scalar padding supplies the same estimate on the complement. -/
theorem hilbertPaddedGalerkinOperator_coercive_of_fixed
    (Q A : E →L[ℝ] E) (κ : ℝ) (hQadj : Q.adjoint = Q)
    (hQidem : ∀ x, Q (Q x) = Q x)
    (hA : ∀ x, Q x = x → κ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ) (x : E) :
    κ * ‖x‖ ^ 2 ≤ ⟪x, hilbertPaddedGalerkinOperator Q A κ x⟫_ℝ := by
  have hqx : ⟪Q x, Q x⟫_ℝ = ⟪x, Q x⟫_ℝ := by
    calc
      _ = ⟪x, Q.adjoint (Q x)⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right Q x (Q x)).symm
      _ = _ := by rw [hQadj, hQidem]
  have horth : ⟪Q x, x - Q x⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith only [hqx, real_inner_comm x (Q x)]
  have hx : Q x + (x - Q x) = x := by abel
  have hnorm : ‖x‖ ^ 2 = ‖Q x‖ ^ 2 + ‖x - Q x‖ ^ 2 := by
    simpa only [hx, pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Q x) (x - Q x) horth
  have hmain : ⟪x, Q (A (Q x))⟫_ℝ = ⟪Q x, A (Q x)⟫_ℝ := by
    calc
      _ = ⟪x, Q.adjoint (A (Q x))⟫_ℝ := by rw [hQadj]
      _ = _ := ContinuousLinearMap.adjoint_inner_right Q x (A (Q x))
  have hrest : ⟪x, x - Q x⟫_ℝ = ‖x - Q x‖ ^ 2 := by
    calc
      _ = ⟪Q x + (x - Q x), x - Q x⟫_ℝ := by rw [hx]
      _ = _ := by rw [inner_add_left, horth, zero_add, real_inner_self_eq_norm_sq]
  change κ * ‖x‖ ^ 2 ≤ ⟪x, Q (A (Q x)) + κ • (x - Q x)⟫_ℝ
  rw [inner_add_right, real_inner_smul_right, hmain, hrest, hnorm, mul_add]
  exact add_le_add (hA (Q x) (hQidem x)) le_rfl

/-- Compression forces the adjoint to preserve the projected range,
    without requiring the unprojected operator to preserve it. -/
theorem hilbertPaddedGalerkinOperator_adjoint_fixed
    (Q A : E →L[ℝ] E) (κ : ℝ) (hQadj : Q.adjoint = Q)
    (hQidem : ∀ x, Q (Q x) = Q x) {x : E} (hx : Q x = x) :
    Q ((hilbertPaddedGalerkinOperator Q A κ).adjoint x) =
      (hilbertPaddedGalerkinOperator Q A κ).adjoint x := by
  rw [hilbertPaddedGalerkinOperator_adjoint_apply Q A κ hQadj x, hx]
  simp only [sub_self, smul_zero, add_zero, hQidem]

end NavierStokes
