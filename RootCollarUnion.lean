import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Set

namespace NavierStokes

/-- A finite root collar can be formed from plateau profiles by taking
    the complement of the product of their complements. -/
def rootCollarUnion {ι X : Type*} (S : Finset ι) (a : ι → X → ℝ) (x : X) : ℝ :=
  1 - ∏ i ∈ S, (1 - a i x)

theorem rootCollarUnion_bounds {ι X : Type*} (S : Finset ι) (a : ι → X → ℝ)
    (x : X) (h : ∀ i ∈ S, a i x ∈ Icc (0 : ℝ) 1) :
    rootCollarUnion S a x ∈ Icc (0 : ℝ) 1 := by
  have hn : 0 ≤ ∏ i ∈ S, (1 - a i x) :=
    Finset.prod_nonneg fun i hi => sub_nonneg.mpr (h i hi).2
  have h₁ : ∏ i ∈ S, (1 - a i x) ≤ 1 :=
    Finset.prod_le_one (fun i hi => sub_nonneg.mpr (h i hi).2)
      (fun i hi => sub_le_self _ (h i hi).1)
  exact ⟨sub_nonneg.mpr h₁, sub_le_self _ hn⟩

theorem rootCollarUnion_eq_one_of_plateau {ι X : Type*} {S : Finset ι} {i : ι}
    {a : ι → X → ℝ} {x : X} (hi : i ∈ S) (h : a i x = 1) :
    rootCollarUnion S a x = 1 := by
  unfold rootCollarUnion
  rw [Finset.prod_eq_zero hi (show 1 - a i x = 0 by rw [h, sub_self]), sub_zero]

/-- Adding one profile leaves a multiplier equal to the new profile
    times the complement of the preceding root mask. -/
theorem rootCollarUnion_insert_sub {ι X : Type*} [DecidableEq ι]
    {S : Finset ι} {i : ι} (hi : i ∉ S) (a : ι → X → ℝ) (x : X) :
    rootCollarUnion (insert i S) a x - rootCollarUnion S a x =
      a i x * (1 - rootCollarUnion S a x) := by
  unfold rootCollarUnion
  rw [Finset.prod_insert hi]
  ring

theorem measurable_rootCollarUnion {ι X : Type*} [MeasurableSpace X]
    (S : Finset ι) (a : ι → X → ℝ) (ha : ∀ i ∈ S, Measurable (a i)) :
    Measurable (rootCollarUnion S a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : rootCollarUnion (∅ : Finset ι) a = fun _ => 0 := by
      funext x
      simp [rootCollarUnion]
    rw [heq]
    exact measurable_const
  | insert i S hi ih =>
    have hS := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have heq : rootCollarUnion (insert i S) a =
        fun x => rootCollarUnion S a x + a i x * (1 - rootCollarUnion S a x) := by
      funext x
      have h := rootCollarUnion_insert_sub hi a x
      linarith
    rw [heq]
    exact hS.add ((ha i (Finset.mem_insert_self i S)).mul (measurable_const.sub hS))

theorem rootCollarUnion_le_sum {ι X : Type*} (S : Finset ι) (a : ι → X → ℝ)
    (x : X) (h : ∀ i ∈ S, a i x ∈ Icc (0 : ℝ) 1) :
    rootCollarUnion S a x ≤ ∑ i ∈ S, a i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rootCollarUnion]
  | insert i S hi ih =>
    have hs : ∀ j ∈ S, a j x ∈ Icc (0 : ℝ) 1 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h₀ := rootCollarUnion_bounds S a x hs
    have hai := (h i (Finset.mem_insert_self i S)).1
    have hd : a i x * (1 - rootCollarUnion S a x) ≤ a i x :=
      mul_le_of_le_one_right hai (sub_le_self _ h₀.1)
    rw [Finset.sum_insert hi]
    linarith [rootCollarUnion_insert_sub hi a x, ih hs]

/-- The total change from adding a finite set of collars is dominated
    by the newly added profiles, even when their supports overlap. -/
theorem rootCollarUnion_sub_bounds {ι X : Type*} [DecidableEq ι]
    {S T : Finset ι} (hST : S ⊆ T) (a : ι → X → ℝ) (x : X)
    (h : ∀ i ∈ T, a i x ∈ Icc (0 : ℝ) 1) :
    0 ≤ rootCollarUnion T a x - rootCollarUnion S a x ∧
      rootCollarUnion T a x - rootCollarUnion S a x ≤ ∑ i ∈ T \ S, a i x := by
  have hs : ∀ i ∈ S, a i x ∈ Icc (0 : ℝ) 1 := fun i hi => h i (hST hi)
  have hdiff : ∀ i ∈ T \ S, a i x ∈ Icc (0 : ℝ) 1 := fun i hi => h i (Finset.mem_sdiff.mp hi).1
  have hprod : ∏ i ∈ T, (1 - a i x) =
      (∏ i ∈ T \ S, (1 - a i x)) * (∏ i ∈ S, (1 - a i x)) :=
    (Finset.prod_sdiff hST).symm
  have heq : rootCollarUnion T a x - rootCollarUnion S a x =
      rootCollarUnion (T \ S) a x * (1 - rootCollarUnion S a x) := by
    unfold rootCollarUnion
    rw [hprod]
    ring
  have h₀ := rootCollarUnion_bounds S a x hs
  have hd := rootCollarUnion_bounds (T \ S) a x hdiff
  rw [heq]
  refine ⟨mul_nonneg hd.1 (sub_nonneg.mpr h₀.2), ?_⟩
  exact (mul_le_of_le_one_right hd.1 (sub_le_self _ h₀.1)).trans
    (rootCollarUnion_le_sum (T \ S) a x hdiff)

/-- A tube containing each profile's support gives the added-tube
    domination for the difference of the two actual collar masks. -/
theorem rootCollarUnion_sub_le_addedTubes {ι X : Type*} [DecidableEq ι]
    {S T : Finset ι} (hST : S ⊆ T) (a : ι → X → ℝ) (tube : ι → Set X) (x : X)
    (h : ∀ i ∈ T, a i x ∈ Icc (0 : ℝ) 1)
    (hsupp : ∀ i ∈ T \ S, x ∉ tube i → a i x = 0) :
    rootCollarUnion T a x - rootCollarUnion S a x ≤
      ∑ i ∈ T \ S, (tube i).indicator (fun _ => (1 : ℝ)) x := by
  refine (rootCollarUnion_sub_bounds hST a x h).2.trans (Finset.sum_le_sum fun i hi => ?_)
  by_cases hx : x ∈ tube i
  · rw [indicator_of_mem hx]
    exact (h i (Finset.mem_sdiff.mp hi).1).2
  · rw [indicator_of_notMem hx, hsupp i hi hx]

end NavierStokes
