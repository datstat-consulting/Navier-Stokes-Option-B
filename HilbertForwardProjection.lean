import HilbertProjectedForcedCrossing

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projecting a strong forward equation produces the paper's off-band
    leakage, with its sign fixed by the dissipative equation convention. -/
theorem projected_forward_hasDerivWithinAt
    {J : Set ℝ} (P : E →L[ℝ] E) (hPid : ∀ x, P (P x) = P x)
    (A : ℝ → E →L[ℝ] E) (u f : ℝ → E)
    (hu : ∀ t ∈ J, HasDerivWithinAt u (-(A t) (u t) + f t) J t) :
    let y (t : ℝ) := P (u t)
    let leakage (t : ℝ) := -P ((A t) (u t - P (u t)))
    ∀ t ∈ J, HasDerivWithinAt y
      (-(P.comp ((A t).comp P)) (y t) + (P (f t) + leakage t)) J t := by
  intro y leakage t ht
  have heq : P (-(A t) (u t) + f t) =
      -(P.comp ((A t).comp P)) (y t) + (P (f t) + leakage t) := by
    dsimp only [y, leakage, ContinuousLinearMap.comp_apply]
    simp only [hPid, map_add, map_neg, map_sub]
    abel
  exact (P.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)).congr_deriv heq

end NavierStokes
