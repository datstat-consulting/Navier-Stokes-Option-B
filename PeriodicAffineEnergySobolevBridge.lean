import AffineCompactSupportL1L2
import PeriodicAffineTestEnergyControl

open MeasureTheory Set

namespace NavierStokes

/-- A root-independent constant converting the compact-core affine test
    energy to the spatial H¹ energy. -/
noncomputable def affineResidualSpatialEnergyConstant (E R : ℝ) : ℝ :=
  let C := (((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)
  let V := (volume (Metric.closedBall (0 : Space) (E * R))).toReal
  2 * ((729 * C + 29160) * E ^ 4 +
    36 * (162 * E ^ 4 + 1640250 * (E ^ 6 + E ^ 4 * R ^ 2))) * (2 * V + 1)

set_option maxHeartbeats 8000000 in
/-- The integrated-source energy is controlled by the spatial H¹ energy
    of a compactly supported test on the normalized affine core. -/
theorem affineResidualTestEnergy_le_spatialH1
    {E R : ℝ} (hE : 1 ≤ E) (hR : 0 ≤ R)
    (e : Space ≃L[ℝ] Space) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) :
    affineResidualTestEnergy E R Ψ ≤ affineResidualSpatialEnergyConstant E R *
      ((∫ y, ‖Ψ y‖ ^ 2) + ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) := by
  let K : Set Space := Metric.closedBall 0 (E * R)
  let V := (volume K).toReal
  let C := (((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)
  let A := 2 * 36 * 1640250 * E ^ 6
  let B := 2 * ((729 * C + 29160) * E ^ 4 +
    36 * (162 * E ^ 4 + 1640250 * E ^ 4 * R ^ 2))
  let u := ∫ y, ‖Ψ y‖ ^ 2
  let d := ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  let x := (∫ y, ‖Ψ y‖) ^ 2
  let y := (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hu : 0 ≤ u := integral_nonneg fun _ => sq_nonneg _
  have hd : 0 ≤ d := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hsupp : tsupport Ψ ⊆ K := by
    intro z hz
    change z ∈ Metric.closedBall (0 : Space) (E * R)
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      _ = ‖e.symm (e z)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e z‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ E * R := mul_le_mul hei (hcore z hz) (norm_nonneg _) hE0
  have hDsupp : tsupport (fderiv ℝ Ψ) ⊆ K := by
    apply (show tsupport (fderiv ℝ Ψ) ⊆ tsupport Ψ from ?_).trans hsupp
    apply closure_minimal _ (isClosed_tsupport Ψ)
    intro z hz
    by_contra hn
    exact hz (fderiv_of_notMem_tsupport ℝ hn)
  have hx : x ≤ V * u :=
    sq_integral_norm_le_support_volume_mul_integral_sq hΨ.continuous (isCompact_closedBall 0 (E * R))
      Metric.isClosed_closedBall.measurableSet hsupp
  have hy : y ≤ V * d :=
    sq_integral_norm_le_support_volume_mul_integral_sq (hΨ.continuous_fderiv one_ne_zero)
      (isCompact_closedBall 0 (E * R)) Metric.isClosed_closedBall.measurableSet hDsupp
  have hU : 2 * x + u ≤ (2 * V + 1) * u := by nlinarith
  have hD : 2 * y + d ≤ (2 * V + 1) * d := by nlinarith
  have hid : affineResidualTestEnergy E R Ψ = A * (2 * x + u) + B * (2 * y + d) := by
    dsimp only [affineResidualTestEnergy, A, B, C, x, y, u, d]
    ring
  have hfactor : affineResidualSpatialEnergyConstant E R = (A + B) * (2 * V + 1) := by
    dsimp only [affineResidualSpatialEnergyConstant, A, B, C, V, K]
    ring
  rw [hid, hfactor]
  change A * (2 * x + u) + B * (2 * y + d) ≤ (A + B) * (2 * V + 1) * (u + d)
  have h₁ := mul_le_mul_of_nonneg_left hU hA
  have h₂ := mul_le_mul_of_nonneg_left hD hB
  have h₃ := mul_nonneg (mul_nonneg hA (by linarith : 0 ≤ 2 * V + 1)) hd
  have h₄ := mul_nonneg (mul_nonneg hB (by linarith : 0 ≤ 2 * V + 1)) hu
  nlinarith

end NavierStokes
