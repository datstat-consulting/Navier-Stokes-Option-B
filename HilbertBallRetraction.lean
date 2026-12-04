import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

open Set
open scoped InnerProductSpace

namespace NavierStokes

/-- A closed ball in a Hilbert space has a bounded nonexpansive retraction.
    Unlike compactly supported smooth cutoffs, this construction does not
    require the ambient space to be finite-dimensional. -/
theorem exists_hilbert_ball_retraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {R : ℝ} (hR : 0 ≤ R) :
    ∃ P : E → E, LipschitzWith 1 P ∧
      (∀ x, ‖P x‖ ≤ R) ∧ (∀ x, ‖x‖ ≤ R → P x = x) := by
  classical
  let K : Set E := Metric.closedBall 0 R
  have hKne : K.Nonempty := ⟨0, by simpa only [K, Metric.mem_closedBall, dist_self] using hR⟩
  have hKcomplete : IsComplete K := Metric.isClosed_closedBall.isComplete
  have hKconvex : Convex ℝ K := convex_closedBall _ _
  choose P hPK hmin using exists_norm_eq_iInf_of_complete_convex hKne hKcomplete hKconvex
  have hvar (x : E) : ∀ w ∈ K, ⟪x - P x, w - P x⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hKconvex (hPK x)).mp (hmin x)
  have hfixed (x : E) (hx : x ∈ K) : P x = x := by
    have h := hvar x x hx
    rw [real_inner_self_eq_norm_sq] at h
    have hzero : ‖x - P x‖ = 0 := by nlinarith [norm_nonneg (x - P x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  refine ⟨P, ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hx := hvar x (P y) (hPK y)
    have hy := hvar y (P x) (hPK x)
    have hinner : ‖P x - P y‖ ^ 2 ≤ ⟪x - y, P x - P y⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right] at hx hy ⊢
      linarith [real_inner_comm x (P x), real_inner_comm x (P y),
        real_inner_comm y (P x), real_inner_comm y (P y), real_inner_comm (P x) (P y)]
    have hcauchy := real_inner_le_norm (x - y) (P x - P y)
    have hnorm : ‖P x - P y‖ ≤ ‖x - y‖ := by
      nlinarith [norm_nonneg (P x - P y), norm_nonneg (x - y)]
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hnorm
  · intro x
    simpa only [K, Metric.mem_closedBall, dist_zero_right] using hPK x
  · intro x hx
    exact hfixed x (by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx)

end NavierStokes
