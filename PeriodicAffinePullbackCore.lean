import PeriodicAffineReceiverPullback

open Set

namespace NavierStokes

set_option maxHeartbeats 2500000 in
/-- A test supported in a physical ball of radius `R / scale` pulls back
    to the affine core `‖e y‖ ≤ R`. The support condition is global in
    physical space, as required by the full-space affine source integral. -/
theorem affinePullbackMovingTest_core_of_physical_support
    {R origin t : ℝ} (scale : ℝˣ) (ha : 0 < (scale : ℝ))
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hsupport : ∀ x, Ψ (physicalTime scale origin t) x ≠ 0 →
      ‖x - center t‖ ≤ (scale : ℝ)⁻¹ * R) :
    ∀ y ∈ tsupport (affinePullbackMovingTest scale origin center e Ψ t), ‖e t y‖ ≤ R := by
  have hclosed : IsClosed {y : Space | ‖e t y‖ ≤ R} :=
    isClosed_Iic.preimage ((e t).continuous.norm)
  apply closure_minimal _ hclosed
  intro y hy
  have hnonzero : Ψ (physicalTime scale origin t)
      (center t + (scale : ℝ)⁻¹ • e t y) ≠ 0 := by
    intro hzero
    apply hy
    simp only [affinePullbackMovingTest, hzero, map_zero]
  have h := hsupport _ hnonzero
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)] at h
  exact le_of_mul_le_mul_left h (inv_pos.mpr ha)

end NavierStokes
