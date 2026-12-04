import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace NavierStokes

/-- Residuals E¹ and E⁶–E⁹ carry the positive sign when the retained
    convection is on the left of the projected core equation. -/
def rootCoreSignedTerm {F : Type*} [Neg F] (i : Fin 13) (z : F) : F :=
  if i.val = 0 ∨ 5 ≤ i.val ∧ i.val ≤ 8 then z else -z

/-- The signed sum of the thirteen projected residual coordinates. -/
def rootSignedCoreResidual {F : Type*} [AddCommGroup F] (z : Fin 13 → F) : F :=
  ∑ i, rootCoreSignedTerm i (z i)

theorem rootSignedCoreResidual_map {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    (A : E →+ F) (z : Fin 13 → E) : A (rootSignedCoreResidual z) = rootSignedCoreResidual (A ∘ z) := by
  unfold rootSignedCoreResidual
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val = 0 ∨ 5 ≤ i.val ∧ i.val ≤ 8
  · simp only [rootCoreSignedTerm, if_pos h, Function.comp_apply]
  · simp only [rootCoreSignedTerm, if_neg h, Function.comp_apply, map_neg]

set_option maxRecDepth 3500 in
theorem rootSignedCoreResidual_vector {F : Type*} [AddCommGroup F]
    (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ : F) :
    rootSignedCoreResidual ![e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃] =
      e₁ - e₂ - e₃ - e₄ - e₅ + e₆ + e₇ + e₈ + e₉ - e₁₀ - e₁₁ - e₁₂ - e₁₃ := by
  norm_num [rootSignedCoreResidual, rootCoreSignedTerm, Fin.sum_univ_succ]
  abel

#print axioms rootSignedCoreResidual_map
#print axioms rootSignedCoreResidual_vector

end NavierStokes
