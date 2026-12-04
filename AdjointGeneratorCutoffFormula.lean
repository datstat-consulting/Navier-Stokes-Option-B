import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace NavierStokes

/-- The compact generator formula in operator-difference form is the
    pointwise adjoint formula used by the physical cutoff balance. -/
theorem adjointGenerator_formula_to_cutoffForm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B D P L G S T : H →L[ℝ] H)
    (hformula : ∀ v, B.adjoint v = D v + P (L
      (G.adjoint (T.adjoint (L (P v)) - S.adjoint (L (P v)))))) :
    ∀ v, B.adjoint v = D v + P (L
      (-G.adjoint (S.adjoint (L (P v))) + G.adjoint (T.adjoint (L (P v))))) := by
  intro v
  simpa only [map_sub, map_add, map_neg, sub_eq_add_neg, add_comm] using hformula v

end NavierStokes

