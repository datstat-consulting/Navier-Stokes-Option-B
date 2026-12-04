import PeriodicAffineMovingCoreCell

open Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- A fixed compact cutoff fits in the cell centred at the moving chart
    centre when the physical scale dominates its frame-expanded support. -/
theorem cutoff_support_fits_moving_centered_cells
    {J : Set ℝ} {scale E R : ℝ} (hscale : 0 < scale) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * (E * ‖chart.toContinuousLinearMap‖ * R) < scale)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hframe : ∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E)
    (χ : V → ℝ) (hsupp : tsupport χ ⊆ Metric.closedBall (0 : V) R) :
    ∀ t ∈ J, tsupport (fun x : Space => χ (chart.symm x)) ⊆
      affinePosition scale (center t) (F t) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (center t i - 1 / 2) (center t i - 1 / 2 + 1)} := by
  let ψ (x : Space) := χ (chart.symm x)
  have hpre : tsupport ψ ⊆ chart.symm ⁻¹' tsupport χ := by
    apply closure_minimal _ ((isClosed_tsupport χ).preimage chart.symm.continuous)
    intro x hx
    exact subset_closure hx
  have hcore : ∀ t ∈ J, ∀ x ∈ tsupport ψ, ‖F t x‖ ≤ E * ‖chart.toContinuousLinearMap‖ * R := by
    intro t ht x hx
    have hy : ‖chart.symm x‖ ≤ R := by
      have hy' := hsupp (hpre hx)
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy'
    have hxnorm : ‖x‖ ≤ ‖chart.toContinuousLinearMap‖ * R := by
      calc
        _ = ‖chart (chart.symm x)‖ := by rw [chart.apply_symm_apply]
        _ ≤ ‖chart.toContinuousLinearMap‖ * ‖chart.symm x‖ := chart.toContinuousLinearMap.le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    calc
      _ ≤ ‖(F t).toContinuousLinearMap‖ * ‖x‖ := (F t).toContinuousLinearMap.le_opNorm _
      _ ≤ E * (‖chart.toContinuousLinearMap‖ * R) :=
        mul_le_mul (hframe t ht) hxnorm (norm_nonneg _) hE
      _ = _ := by ring
  exact moving_affineCore_fits_centered_cells hscale hlarge F center hcore

end NavierStokes
