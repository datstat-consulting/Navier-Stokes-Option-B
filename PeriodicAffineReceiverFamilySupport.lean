import PeriodicAffineReceiverPullback

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- One compact chart support works for every physical moving test
    supported in the specified compact set. -/
theorem affinePullbackMovingTest_uniform_support_for_family {l h r s origin : ℝ}
    (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center (Icc l h))
    (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc l h))
    (hclock : MapsTo (physicalTime scale origin) (Icc l h) (Icc r s))
    (K : Set Space) (hK : IsCompact K) :
    ∃ K' : Set Space, IsCompact K' ∧
      ∀ Ψ : ℝ → Space → Space, (∀ t ∈ Icc r s, tsupport (Ψ t) ⊆ K) →
      ∀ t ∈ Icc l h, tsupport (affinePullbackMovingTest scale origin center e Ψ t) ⊆ K' := by
  let D (t : ℝ) : Space →L[ℝ] Space := (e t).symm.toContinuousLinearMap
  have hD : ContinuousOn D (Icc l h) := continuousOn_affineFrame_inverse he
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  obtain ⟨Kbound, hKbound⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := ‖(scale : ℝ)‖ * (max 0 B * (max 0 Kbound + max 0 C))
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  intro Ψ hsupp t ht
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  let x := center t + (scale : ℝ)⁻¹ • (e t y)
  have hxK : x ∈ K := by
    apply hsupp _ (hclock ht)
    by_contra hx
    have hzero : Ψ (physicalTime scale origin t) x = 0 := image_eq_zero_of_notMem_tsupport hx
    apply hy
    change spatialTranspose (e t).toContinuousLinearMap (Ψ (physicalTime scale origin t) x) = 0
    rw [hzero, map_zero]
  have hxbound : ‖x‖ ≤ max 0 Kbound := (hKbound x hxK).trans (le_max_right _ _)
  have hcbound : ‖center t‖ ≤ max 0 C := (hC t ht).trans (le_max_right _ _)
  have hDbound : ‖D t‖ ≤ max 0 B := (hB t ht).trans (le_max_right _ _)
  have hsub : ‖x - center t‖ ≤ max 0 Kbound + max 0 C :=
    (norm_sub_le _ _).trans (add_le_add hxbound hcbound)
  have hy_eq : y = (scale : ℝ) • D t (x - center t) := by
    dsimp only [x, D]
    simp only [add_sub_cancel_left, map_smul, smul_smul]
    rw [mul_inv_cancel₀ scale.ne_zero, one_smul]
    exact ((e t).symm_apply_apply y).symm
  rw [Metric.mem_closedBall, dist_zero_right, hy_eq, norm_smul]
  calc
    _ ≤ ‖(scale : ℝ)‖ * (‖D t‖ * ‖x - center t‖) :=
      mul_le_mul_of_nonneg_left ((D t).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖(scale : ℝ)‖ * (max 0 B * (max 0 Kbound + max 0 C)) := by
      gcongr
    _ = R := rfl

end NavierStokes
