import HilbertAdjointInvariantSubspace

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem hilbertPaddedGalerkinOperator_adjoint_apply
    (Q A : E →L[ℝ] E) (κ : ℝ) (hQ : Q.adjoint = Q) (z : E) :
    (hilbertPaddedGalerkinOperator Q A κ).adjoint z =
      Q (A.adjoint (Q z)) + κ • (z - Q z) := by
  calc
    _ = A.adjoint z - (A - hilbertPaddedGalerkinOperator Q A κ).adjoint z := by
      simp only [map_sub, ContinuousLinearMap.sub_apply]
      abel
    _ = A.adjoint z - (A.adjoint z - Q (A.adjoint (Q z)) - κ • (z - Q z)) := by
      rw [hilbertPaddedGalerkinOperator_adjoint_error Q A κ hQ z]
    _ = _ := by abel

/-- A padded compression preserves every subspace preserved by both
    the projection and the uncompressed adjoint. -/
theorem hilbertPaddedGalerkinOperator_adjoint_mem
    (W : Submodule ℝ E) (Q A : E →L[ℝ] E) (κ : ℝ) (hQ : Q.adjoint = Q)
    (hQW : ∀ x ∈ W, Q x ∈ W) (hAW : ∀ x ∈ W, A.adjoint x ∈ W)
    {x : E} (hx : x ∈ W) : (hilbertPaddedGalerkinOperator Q A κ).adjoint x ∈ W := by
  rw [hilbertPaddedGalerkinOperator_adjoint_apply Q A κ hQ x]
  exact W.add_mem (hQW _ (hAW _ (hQW _ hx))) (W.smul_mem κ (W.sub_mem hx (hQW _ hx)))

set_option maxHeartbeats 3000000 in
/-- Projected terminal packets and the limiting terminal packet stay
    in an adjoint-invariant subspace throughout the backward evolution. -/
theorem hilbert_padded_adjoints_mem_invariant_subspace
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (Q : ℕ → E →L[ℝ] E) (hQadj : ∀ n, (Q n).adjoint = Q n)
    (hQidem : ∀ n x, Q n (Q n x) = Q n x)
    (hQW : ∀ n x, x ∈ W → Q n x ∈ W)
    (A : ℝ → E →L[ℝ] E)
    (hAcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ)
    (hAW : ∀ t ∈ Icc a b, ∀ x ∈ W, (A t).adjoint x ∈ W)
    (z : ℝ → E) (w : ℕ → ℝ → E) (φ : E) (hφ : φ ∈ W)
    (hzterm : z b = φ) (hwterm : ∀ n, w n b = Q n φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
      ((hilbertPaddedGalerkinOperator (Q n) (A t) κ).adjoint (w n t)) (Icc a b) t) :
    (∀ t ∈ Icc a b, z t ∈ W) ∧ ∀ n t, t ∈ Icc a b → w n t ∈ W := by
  refine ⟨hilbert_adjoint_mem_invariant_subspace hab hκ W A hAcoercive hAW z φ hφ hzterm hz, ?_⟩
  intro n
  let B (t : ℝ) := hilbertPaddedGalerkinOperator (Q n) (A t) κ
  have hBcoercive (t : ℝ) (ht : t ∈ Icc a b) (x : E) : κ * ‖x‖ ^ 2 ≤ ⟪x, B t x⟫_ℝ :=
    hilbertPaddedGalerkinOperator_coercive (Q n) (A t) κ (hQadj n) (hQidem n) (hAcoercive t ht) x
  have hBW (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : x ∈ W) : (B t).adjoint x ∈ W :=
    hilbertPaddedGalerkinOperator_adjoint_mem W (Q n) (A t) κ (hQadj n)
      (fun y hy => hQW n y hy) (hAW t ht) hx
  exact hilbert_adjoint_mem_invariant_subspace hab hκ W B hBcoercive hBW
    (w n) (Q n φ) (hQW n φ hφ) (hwterm n) (hw n)

end NavierStokes
