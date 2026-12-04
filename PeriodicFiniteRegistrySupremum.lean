import PeriodicFiniteRegistryAllowance

open Set
open scoped BigOperators

namespace NavierStokes

/-- Uniform per-cell bounds control the sum of the separate running-work
    suprema over any nonempty time set. -/
theorem finiteRegistry_sum_three_sup_le {ι α : Type*} (cells : Finset ι)
    {allowance : ℝ} (hallowance : 0 < allowance) (I : Set α) (hI : I.Nonempty)
    (f g h : ι → α → ℝ)
    (hwork : ∀ i ∈ cells, ∀ t ∈ I,
      |f i t| ≤ finiteRegistryTolerance cells allowance ∧
      |g i t| ≤ finiteRegistryTolerance cells allowance ∧
      |h i t| ≤ finiteRegistryTolerance cells allowance) :
    ∑ i ∈ cells, (sSup ((fun t => |f i t|) '' I) +
      sSup ((fun t => |g i t|) '' I) + sSup ((fun t => |h i t|) '' I)) ≤ allowance := by
  let τ := finiteRegistryTolerance cells allowance
  have hτ : 0 ≤ τ := (finiteRegistryTolerance_pos cells hallowance).le
  let F (i : ι) := sSup ((fun t => |f i t|) '' I)
  let G (i : ι) := sSup ((fun t => |g i t|) '' I)
  let H (i : ι) := sSup ((fun t => |h i t|) '' I)
  have hsup (i : ι) (hi : i ∈ cells) : F i ≤ τ ∧ G i ≤ τ ∧ H i ≤ τ := by
    refine ⟨?_, ?_, ?_⟩
    all_goals
      apply csSup_le
      · obtain ⟨t, ht⟩ := hI
        exact ⟨_, t, ht, rfl⟩
      · rintro _ ⟨t, ht, rfl⟩
        first | exact (hwork i hi t ht).1 | exact (hwork i hi t ht).2.1 | exact (hwork i hi t ht).2.2
  have htotal := finiteRegistry_sum_three_work_le cells hallowance
    (fun i => max (F i) 0) (fun i => max (G i) 0) (fun i => max (H i) 0) (by
      intro i hi
      obtain ⟨hf, hg, hh⟩ := hsup i hi
      refine ⟨?_, ?_, ?_⟩ <;> rw [abs_of_nonneg (le_max_right _ _)]
      · exact max_le hf hτ
      · exact max_le hg hτ
      · exact max_le hh hτ)
  calc
    _ ≤ ∑ i ∈ cells, (|max (F i) 0| + |max (G i) 0| + |max (H i) 0|) := by
      apply Finset.sum_le_sum
      intro i hi
      have hf := (le_max_left (F i) 0).trans (le_abs_self _)
      have hg := (le_max_left (G i) 0).trans (le_abs_self _)
      have hh := (le_max_left (H i) 0).trans (le_abs_self _)
      linarith
    _ ≤ allowance := htotal

end NavierStokes
