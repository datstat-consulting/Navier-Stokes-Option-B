import AnnularProjection

/-!
# Signed residual for changes of the root mask

The commutator and quadratic defect terms follow from projecting the
original equation and moving the retained quadratic term to the left.
This module also records the exact signed change of that residual when
the finite hull is enlarged, before estimating the contributions.
-/

open scoped BigOperators

namespace NavierStokes

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- The residual of the masked velocity in the original equation. -/
def maskedMomentumResidual (D : E →+ F) (Q : E →+ E) (B : E →+ (E →+ F)) (v : E) : F :=
  D (Q v) + B (Q v) (Q v)

/-- Signed decomposition of the masked equation before an output
    projection. The four quadratic defects have the signs obtained
    from moving the retained quadratic term to the left. -/
theorem maskedMomentumResidual_eq
    (D Q : E →+ E) (B : E →+ (E →+ E)) (v source : E)
    (heq : D v + B v v = source) :
    let w := Q v
    let z := v - w
    maskedMomentumResidual D Q B v =
      (D w - Q (D v)) - (Q (B w w) - B w w) -
        Q (B w z) - Q (B z w) - Q (B z z) + Q source := by
  intro w z
  have hp := annular_projected_masked_equation (AddMonoidHom.id E) Q D B v source heq
  change D w = D w - Q (D v) - B w w - (Q (B w w) - B w w) -
    Q (B w z) - Q (B z w) - Q (B z z) + Q source at hp
  change D w + B w w = _
  calc
    _ = (D w - Q (D v) - B w w - (Q (B w w) - B w w) -
          Q (B w z) - Q (B z w) - Q (B z z) + Q source) + B w w :=
      congrArg (fun x => x + B w w) hp
    _ = _ := by abel

/-- The linear momentum values may include derivatives of the masked and
    original paths, evaluated before the bilinear decomposition. -/
theorem signedMomentumBalance_of_split
    (P : F →+ F) (B : E →+ (E →+ F)) (v w z : E) (Dv Dw source : F)
    (hv : v = w + z) (heq : Dv + B v v = source) :
    Dw + B w w =
      (Dw - P Dv) - (P (B w w) - B w w) -
        P (B w z) - P (B z w) - P (B z z) + P source := by
  have hB : P (B v v) = P (B w w) + P (B w z) + P (B z w) + P (B z z) := by
    rw [hv]
    simp only [map_add, AddMonoidHom.add_apply]
    abel
  rw [← heq, map_add, hB]
  abel

/-- The mask on the residual acts in its weak space, where the same
    signed decomposition holds. -/
theorem maskedMomentumResidual_eq_of_residual_mask
    (D : E →+ F) (Q : E →+ E) (P : F →+ F) (B : E →+ (E →+ F))
    (v : E) (source : F) (heq : D v + B v v = source) :
    let w := Q v
    let z := v - w
    maskedMomentumResidual D Q B v =
      (D w - P (D v)) - (P (B w w) - B w w) -
        P (B w z) - P (B z w) - P (B z z) + P source := by
  intro w z
  have hv : v = w + z := by dsimp only [z]; abel
  exact signedMomentumBalance_of_split P B v w z (D v) (D w) source hv heq

/-- The projected finite-root commutator is the linear contribution to
    the projected signed balance for the actual velocity split. -/
theorem projected_signedMomentumBalance_of_split
    {G : Type*} [AddCommGroup G] (P : F →+ F) (π : F →+ G)
    (B : E →+ (E →+ F)) (v w z : E) (Dv Dw source : F) (R : G)
    (hv : v = w + z) (heq : Dv + B v v = source) (hR : R = π (Dw - P Dv)) :
    π (Dw + B w w) =
      R - (π (P (B w w)) - π (B w w)) -
        π (P (B w z)) - π (P (B z w)) - π (P (B z z)) + π (P source) := by
  rw [hR]
  have h := congrArg π (signedMomentumBalance_of_split P B v w z Dv Dw source hv heq)
  simpa only [map_add, map_sub] using h

/-- Applying a fixed readout to the exact masked balance preserves each
    signed contribution. The readout is applied after the residual mask. -/
theorem projected_maskedMomentumResidual_eq_of_residual_mask
    {G : Type*} [AddCommGroup G] (D : E →+ F) (Q : E →+ E) (P : F →+ F)
    (π : F →+ G) (B : E →+ (E →+ F)) (v : E) (source : F)
    (heq : D v + B v v = source) :
    let w := Q v
    let z := v - w
    π (maskedMomentumResidual D Q B v) =
      π (D w - P (D v)) - (π (P (B w w)) - π (B w w)) -
        π (P (B w z)) - π (P (B z w)) - π (P (B z z)) + π (P source) := by
  intro w z
  have h := congrArg π (maskedMomentumResidual_eq_of_residual_mask D Q P B v source heq)
  simpa only [map_add, map_sub, w, z] using h

/-- Signed change of the momentum residual caused by adding a velocity
    increment to the masked field. -/
def maskedMomentumResidualIncrement
    (D : E →+ F) (B : E →+ (E →+ F)) (w increment : E) : F :=
  D increment + B w increment + B increment w + B increment increment

/-- Replacing the mask changes the exact PDE residual by the signed
    increment of the equation, including all mixed quadratic terms. -/
theorem maskedMomentumResidual_update
    (D : E →+ F) (Q Q' : E →+ E) (B : E →+ (E →+ F)) (v : E) :
    maskedMomentumResidual D Q' B v =
      maskedMomentumResidual D Q B v +
        maskedMomentumResidualIncrement D B (Q v) (Q' v - Q v) := by
  let w := Q v
  let inc := Q' v - w
  have hnew : Q' v = w + inc := by dsimp only [inc]; abel
  change D (Q' v) + B (Q' v) (Q' v) =
    (D w + B w w) + (D inc + B w inc + B inc w + B inc inc)
  rw [hnew]
  simp only [map_add, AddMonoidHom.add_apply]
  abel

/-- Inserting an isolated child contributes its equation and both mixed
    predecessor-child terms. The remaining signed increment uses the
    overlap discrepancy between the enlarged mask and the disjoint sum. -/
theorem maskedMomentumResidualIncrement_eq_child_mixed_overlap
    (D : E →+ F) (B : E →+ (E →+ F)) (predecessor child enlarged : E) :
    maskedMomentumResidualIncrement D B predecessor (enlarged - predecessor) =
      (D child + B child child) + (B predecessor child + B child predecessor) +
        maskedMomentumResidualIncrement D B (predecessor + child) (enlarged - (predecessor + child)) := by
  have hdiff (a b : E) : maskedMomentumResidualIncrement D B a (b - a) =
      (D b + B b b) - (D a + B a a) := by
    let z := b - a
    have hb : b = a + z := by dsimp only [z]; abel
    change maskedMomentumResidualIncrement D B a z = _
    rw [hb]
    simp only [maskedMomentumResidualIncrement, map_add, AddMonoidHom.add_apply]
    abel
  rw [hdiff, hdiff]
  simp only [map_add, AddMonoidHom.add_apply]
  abel

/-- A finite sequence of mask insertions accounts for the final signed
    residual by one increment per insertion, starting at the given root. -/
theorem maskedMomentumResidual_prefix
    (D : E →+ F) (B : E →+ (E →+ F)) (Q : ℕ → E →+ E) (v : E) (N : ℕ) :
    maskedMomentumResidual D (Q N) B v =
      maskedMomentumResidual D (Q 0) B v +
        ∑ j ∈ Finset.range N, maskedMomentumResidualIncrement D B (Q j v) (Q (j + 1) v - Q j v) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    exact maskedMomentumResidual_update D (Q N) (Q (N + 1)) B v

end NavierStokes
