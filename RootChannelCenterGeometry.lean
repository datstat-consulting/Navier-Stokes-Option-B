import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NavierStokes

/-- A reciprocal-scale displacement on each causal edge gives the center
    bound on the whole chain. -/
theorem rootCenter_dist_le_of_edgeBound
    {X : Type*} [PseudoMetricSpace X] (center : ℕ → X) (scale : ℕ → ℝ)
    (hscale : ∀ j, 0 < scale j) {C A : ℝ} (hC : 0 ≤ C)
    (hsum : Summable fun j => (scale j)⁻¹)
    (hCarleson : scale 0 * (∑' j, (scale j)⁻¹) ≤ A)
    (hEdge : ∀ j, dist (center j) (center (j + 1)) ≤
      C * (scale j)⁻¹ + C * (scale (j + 1))⁻¹) :
    ∀ n, scale 0 * dist (center 0) (center n) ≤ 2 * C * A := by
  let radius (j : ℕ) := (scale j)⁻¹
  have hr (j : ℕ) : 0 ≤ radius j := inv_nonneg.mpr (hscale j).le
  change ∀ j, dist (center j) (center (j + 1)) ≤ C * radius j + C * radius (j + 1) at hEdge
  have hPrefix (n : ℕ) : dist (center 0) (center n) + C * radius n ≤
      2 * C * ∑ j ∈ Finset.range (n + 1), radius j := by
    induction n with
    | zero =>
      simp only [dist_self, zero_add, Finset.sum_range_one]
      nlinarith [mul_nonneg hC (hr 0)]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      calc
        _ ≤ (dist (center 0) (center n) + C * radius n) + 2 * C * radius (n + 1) := by
          linarith [dist_triangle (center 0) (center n) (center (n + 1)), hEdge n]
        _ ≤ _ := add_le_add ih le_rfl
  intro n
  have hdist := (le_add_of_nonneg_right (mul_nonneg hC (hr n))).trans (hPrefix n)
  have hmass := hsum.sum_le_tsum (Finset.range (n + 1)) (fun j _ => hr j)
  calc
    scale 0 * dist (center 0) (center n) ≤
        scale 0 * (2 * C * ∑' j, radius j) :=
      mul_le_mul_of_nonneg_left
        (hdist.trans (mul_le_mul_of_nonneg_left hmass (by positivity))) (hscale 0).le
    _ = 2 * C * (scale 0 * ∑' j, radius j) := by ring
    _ ≤ 2 * C * A := mul_le_mul_of_nonneg_left hCarleson (by positivity)

/-- Overlapping interaction collars in one transported chart give the
    reciprocal-scale edge displacements of the causal chain. -/
theorem rootCenter_dist_le_of_collarOverlap
    {X : Type*} [PseudoMetricSpace X] (center : ℕ → X) (scale : ℕ → ℝ)
    (hscale : ∀ j, 0 < scale j) {C A : ℝ} (hC : 0 ≤ C)
    (hsum : Summable fun j => (scale j)⁻¹)
    (hCarleson : scale 0 * (∑' j, (scale j)⁻¹) ≤ A)
    (hOverlap : ∀ j, ∃ y : X,
      dist (center j) y ≤ C * (scale j)⁻¹ ∧
      dist (center (j + 1)) y ≤ C * (scale (j + 1))⁻¹) :
    ∀ n, scale 0 * dist (center 0) (center n) ≤ 2 * C * A := by
  refine rootCenter_dist_le_of_edgeBound center scale hscale hC hsum hCarleson fun j => ?_
  obtain ⟨y, hleft, hright⟩ := hOverlap j
  rw [dist_comm] at hright
  exact (dist_triangle (center j) y (center (j + 1))).trans (add_le_add hleft hright)

end NavierStokes
