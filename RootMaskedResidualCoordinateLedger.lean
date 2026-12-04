import RootMaskedMomentumLedger
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.NormNum

/-!
# Signed root-mask changes in the time norm

Each transfer is subtracted once from the predecessor ledger. The
finite sum of the remaining signed changes represents the residual in
the fixed root time domain.
-/

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace NavierStokes

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

theorem maskedMomentumResidual_prefix_sub_transfers
    (D : E →+ F) (B : E →+ (E →+ F)) (Q : ℕ → E →+ E)
    (v : E) (transfer : ℕ → F) (N : ℕ) :
    maskedMomentumResidual D (Q N) B v - ∑ j ∈ Finset.range N, transfer j =
      maskedMomentumResidual D (Q 0) B v +
        ∑ j ∈ Finset.range N,
          (maskedMomentumResidualIncrement D B (Q j v) (Q (j + 1) v - Q j v) -
            transfer j) := by
  rw [maskedMomentumResidual_prefix, Finset.sum_sub_distrib, add_sub_assoc]

/-- The full signed residual of the actual final mask has one terminal
    boundary term when each local insertion advances the same boundary
    residual. The step identity takes place in the equation space. -/
theorem maskedMomentumResidual_prefix_of_advancing_boundary
    (D : E →+ F) (B : E →+ (E →+ F)) (Q : ℕ → E →+ E) (v : E)
    (boundary remainder : ℕ → F) (start : F) (N : ℕ)
    (hstart : maskedMomentumResidual D (Q 0) B v = start + boundary 0)
    (hstep : ∀ j < N,
      maskedMomentumResidualIncrement D B (Q j v) (Q (j + 1) v - Q j v) =
        remainder j + (boundary (j + 1) - boundary j)) :
    maskedMomentumResidual D (Q N) B v = start + (∑ j ∈ Finset.range N, remainder j) + boundary N := by
  induction N with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using hstart
  | succ N ih =>
    have hprev := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    rw [maskedMomentumResidual_update D (Q N) (Q (N + 1)) B v, hprev, hstep N (Nat.lt_succ_self N),
      Finset.sum_range_succ]
    abel

private theorem ae_coeFn_sum_fourThirds
    {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    {μ : Measure X} (S : Finset ι) (f : ι → Lp H (4 / 3) μ) :
    ((∑ j ∈ S, f j : Lp H (4 / 3) μ) : X → H) =ᵐ[μ]
      fun t => ∑ j ∈ S, f j t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (Lp.coeFn_zero (μ := μ) (p := 4 / 3) (E := H))
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [ih, Lp.coeFn_add (f j) (∑ i ∈ S, f i)] with t ht hsum
    simpa only [Finset.sum_insert hj, Pi.add_apply, ht] using hsum

/-- An additive readout of the signed predecessor equation gives the exact
    (L^{4/3}) coordinate identity and triangle bound after all transfers
    through the selected depth. -/
theorem maskedMomentumResidual_prefix_in_timeLp
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] {μ : Measure X}
    (read : F →+ (X → H))
    (D : E →+ F) (B : E →+ (E →+ F)) (Q : ℕ → E →+ E)
    (v : E) (transfer : ℕ → F) (N : ℕ)
    (start : Lp H (4 / 3) μ) (step : ℕ → Lp H (4 / 3) μ)
    (hstart : read (maskedMomentumResidual D (Q 0) B v) =ᵐ[μ] (start : X → H))
    (hstep : ∀ j ∈ Finset.range N,
      read (maskedMomentumResidualIncrement D B (Q j v) (Q (j + 1) v - Q j v) -
        transfer j) =ᵐ[μ] (step j : X → H)) :
    let R := start + ∑ j ∈ Finset.range N, step j
    (read (maskedMomentumResidual D (Q N) B v - ∑ j ∈ Finset.range N, transfer j) =ᵐ[μ]
      (R : X → H)) ∧ ‖R‖ ≤ ‖start‖ + ∑ j ∈ Finset.range N, ‖step j‖ := by
  have hp : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
    norm_num [ENNReal.toReal_div]
  letI : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨hp⟩
  let c (j : ℕ) := maskedMomentumResidualIncrement D B (Q j v) (Q (j + 1) v - Q j v) -
    transfer j
  dsimp only
  constructor
  · rw [maskedMomentumResidual_prefix_sub_transfers, map_add, map_sum]
    change (read (maskedMomentumResidual D (Q 0) B v) + ∑ j ∈ Finset.range N, read (c j)) =ᵐ[μ] _
    have hall : ∀ᵐ t ∂μ, ∀ j ∈ Finset.range N, read (c j) t = step j t :=
      (ae_ball_iff (Finset.range N).finite_toSet.countable).mpr hstep
    filter_upwards [hstart, hall, ae_coeFn_sum_fourThirds (Finset.range N) step,
      Lp.coeFn_add start (∑ j ∈ Finset.range N, step j)] with t ht hc hs hadd
    rw [Pi.add_apply, Finset.sum_apply, ht, hadd, Pi.add_apply, hs]
    exact congrArg (fun z => start t + z) (Finset.sum_congr rfl fun j hj => hc j hj)
  · exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))

end NavierStokes
