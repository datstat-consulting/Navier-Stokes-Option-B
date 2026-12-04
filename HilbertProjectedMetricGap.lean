import HilbertPaddedGalerkinInvariant

open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Orthogonal compression preserves the metric-energy pairing when the
    projection commutes with the metric and the stretch preserves its range. -/
theorem projected_metric_gap_of_commutation
    (Q A F S : E →L[ℝ] E) (padding κ : ℝ) (hQadj : Q.adjoint = Q)
    (hQF : ∀ x, Q (F x) = F (Q x))
    (hS : ∀ x, Q x = x → Q (S x) = S x)
    (hgap : ∀ x, Q x = x → κ * ‖F x‖ ^ 2 ≤ ⟪F x, F (A.adjoint x - S x)⟫_ℝ)
    (x : E) (hx : Q x = x) :
    κ * ‖F x‖ ^ 2 ≤
      ⟪F x, F ((hilbertPaddedGalerkinOperator Q A padding).adjoint x - S x)⟫_ℝ := by
  have hprojected : (hilbertPaddedGalerkinOperator Q A padding).adjoint x = Q (A.adjoint x) := by
    rw [hilbertPaddedGalerkinOperator_adjoint_apply Q A padding hQadj x, hx, sub_self, smul_zero, add_zero]
  have hFx : Q (F x) = F x := by rw [hQF, hx]
  have hFcomp : F (Q (A.adjoint x) - S x) = Q (F (A.adjoint x - S x)) := by
    simp only [map_sub, hQF, hS x hx]
  have hpair : ⟪F x, Q (F (A.adjoint x - S x))⟫_ℝ =
      ⟪F x, F (A.adjoint x - S x)⟫_ℝ := by
    calc
      _ = ⟪F x, Q.adjoint (F (A.adjoint x - S x))⟫_ℝ := by rw [hQadj]
      _ = ⟪Q (F x), F (A.adjoint x - S x)⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_right Q (F x) _
      _ = _ := by rw [hFx]
  rw [hprojected, hFcomp, hpair]
  exact hgap x hx

end NavierStokes
