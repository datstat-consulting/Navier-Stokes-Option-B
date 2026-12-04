import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace NavierStokes

/-- A positive per-cell tolerance whose three contributions have a total
    allowance independent of the number of cells. -/
noncomputable def finiteRegistryTolerance {ι : Type*} (cells : Finset ι) (allowance : ℝ) : ℝ :=
  allowance / (3 * ((cells.card : ℝ) + 1))

theorem finiteRegistryTolerance_pos {ι : Type*} (cells : Finset ι) {allowance : ℝ}
    (hallowance : 0 < allowance) : 0 < finiteRegistryTolerance cells allowance := by
  unfold finiteRegistryTolerance
  positivity

/-- Three signed work terms per cell fit the prescribed total allowance
    when each is bounded by the finite registry tolerance. -/
theorem finiteRegistry_sum_three_work_le {ι : Type*} (cells : Finset ι) {allowance : ℝ}
    (hallowance : 0 < allowance) (f g h : ι → ℝ)
    (hwork : ∀ i ∈ cells, |f i| ≤ finiteRegistryTolerance cells allowance ∧
      |g i| ≤ finiteRegistryTolerance cells allowance ∧
      |h i| ≤ finiteRegistryTolerance cells allowance) :
    ∑ i ∈ cells, (|f i| + |g i| + |h i|) ≤ allowance := by
  let n : ℝ := cells.card
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hden : 0 < 3 * (n + 1) := by positivity
  have hnum : 3 * n * allowance ≤ 3 * (n + 1) * allowance := by nlinarith [hallowance.le]
  have htotal : n * (3 * finiteRegistryTolerance cells allowance) ≤ allowance := by
    dsimp only [finiteRegistryTolerance]
    change n * (3 * (allowance / (3 * (n + 1)))) ≤ allowance
    calc
      _ = (3 * n * allowance) / (3 * (n + 1)) := by ring
      _ ≤ (3 * (n + 1) * allowance) / (3 * (n + 1)) := div_le_div_of_nonneg_right hnum hden.le
      _ = allowance := by field_simp
  calc
    _ ≤ ∑ _i ∈ cells, (3 * finiteRegistryTolerance cells allowance) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hf, hg, hh⟩ := hwork i hi
      linarith
    _ = n * (3 * finiteRegistryTolerance cells allowance) := by simp [n, Finset.sum_const, nsmul_eq_mul]
    _ ≤ allowance := htotal

end NavierStokes
