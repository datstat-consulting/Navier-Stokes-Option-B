import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped InnerProductSpace

namespace NavierStokes

/-- A charged unit endpoint packet either detects the localized component
    or forces a lower bound on the complementary state. -/
theorem charged_endpoint_localized_or_complement
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Q : H →L[ℝ] H) (hself : Q.adjoint = Q) (hQ : ‖Q‖ ≤ 1)
    (x φ : H) {δ : ℝ} (hφ : ‖φ‖ ≤ 1) (hcharge : δ ≤ |⟪x, φ⟫_ℝ|) :
    ‖Q φ‖ ≤ 1 ∧
      (δ / 2 ≤ |⟪x, Q φ⟫_ℝ| ∨ δ / 2 ≤ ‖x - Q x‖) := by
  have hQφ' : ‖Q φ‖ ≤ ‖φ‖ := by simpa only [one_mul] using Q.le_of_opNorm_le hQ φ
  have hQφ : ‖Q φ‖ ≤ 1 := hQφ'.trans hφ
  refine ⟨hQφ, ?_⟩
  by_cases hlocal : δ / 2 ≤ |⟪x, Q φ⟫_ℝ|
  · exact Or.inl hlocal
  · right
    have hsym : ⟪x, Q φ⟫_ℝ = ⟪Q x, φ⟫_ℝ := by
      have h := ContinuousLinearMap.adjoint_inner_right Q x φ
      rw [hself] at h
      exact h
    have hsplit : ⟪x, φ⟫_ℝ = ⟪x, Q φ⟫_ℝ + ⟪x - Q x, φ⟫_ℝ := by
      rw [inner_sub_left, hsym]
      ring
    have htriangle := abs_add_le ⟪x, Q φ⟫_ℝ ⟪x - Q x, φ⟫_ℝ
    have hcomp : δ / 2 ≤ |⟪x - Q x, φ⟫_ℝ| := by
      rw [hsplit] at hcharge
      have hlocal' := lt_of_not_ge hlocal
      linarith
    have hcauchy := abs_real_inner_le_norm (x - Q x) φ
    have hnorm : ‖x - Q x‖ * ‖φ‖ ≤ ‖x - Q x‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hφ (norm_nonneg (x - Q x))
    exact hcomp.trans (hcauchy.trans hnorm)

end NavierStokes
