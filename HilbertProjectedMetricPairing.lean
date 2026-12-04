import HilbertProjectedMetricGap

open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Compression does not change the metric pairing at an individual
    projected vector when the metric commutes with the projection. -/
theorem projected_metric_pairing_eq
    (Q A F S : E →L[ℝ] E) (padding : ℝ) (hQadj : Q.adjoint = Q)
    (hQF : ∀ x, Q (F x) = F (Q x))
    (x : E) (hx : Q x = x) (hSx : Q (S x) = S x) :
    ⟪F x, F ((hilbertPaddedGalerkinOperator Q A padding).adjoint x - S x)⟫_ℝ =
      ⟪F x, F (A.adjoint x - S x)⟫_ℝ := by
  have hprojected : (hilbertPaddedGalerkinOperator Q A padding).adjoint x = Q (A.adjoint x) := by
    rw [hilbertPaddedGalerkinOperator_adjoint_apply Q A padding hQadj x, hx, sub_self, smul_zero, add_zero]
  have hFx : Q (F x) = F x := by rw [hQF, hx]
  have hFcomp : F (Q (A.adjoint x) - S x) = Q (F (A.adjoint x - S x)) := by
    simp only [map_sub, hQF, hSx]
  rw [hprojected, hFcomp, ← hQadj, ContinuousLinearMap.adjoint_inner_right, hFx]

end NavierStokes
