import HilbertProjectedGenerator

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projecting the equation retains the interaction between the operator
    and the part outside the band as an explicit leakage term. -/
theorem hasDerivWithinAt_projected_with_leakage
    {J : Set ℝ} {t : ℝ} (Q B : E →L[ℝ] E) {u : ℝ → E} {f : E}
    (hu : HasDerivWithinAt u (-B (u t) + f) J t) :
    HasDerivWithinAt (fun s => Q (u s))
      (-Q (B (Q (u t))) + Q f - Q (B (u t - Q (u t)))) J t := by
  have h := Q.hasFDerivAt.comp_hasDerivWithinAt t hu
  convert h using 1
  simp only [map_add, map_neg, map_sub]
  abel

end NavierStokes
