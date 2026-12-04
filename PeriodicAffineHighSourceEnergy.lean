import PeriodicAffineHighSourceBound
import PeriodicAffineIntegratedSourceBound

open MeasureTheory

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- When the second-input cutoff is at least the root scale, the high
    affine source test is bounded by the existing test energy times
    `2 / (scale * cutoff)`. -/
theorem norm_sq_finiteAffineResidualSource_high_le_test_energy
    {M scale E R cutoff : ℝ} (hM : 1 ≤ M) (hscale : 1 ≤ scale) (hMscale : M ≤ scale)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hlarge : 2 * R < scale)
    (hscaleCutoff : scale ≤ cutoff) (hseparate : 2 * M ≤ cutoff)
    (S : Finset WaveVector) (hS : ∀ k ∈ S, cutoff ≤ frequencyMagnitude k)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (he : ‖e.toContinuousLinearMap‖ ≤ E) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E)
    (center : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R) :
    ‖finitePeriodicSourceTest 1 (affineResidualInputPairs M S)
        (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
      (2 / (scale * cutoff)) * affineResidualTestEnergy E R Ψ := by
  let U := ∫ y, ‖Ψ y‖ ^ 2
  let Ufull := 2 * (∫ y, ‖Ψ y‖) ^ 2 + U
  let D := ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2
  let Dmix := 2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 + D
  let Cπ := (((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)
  let X := E ^ 4 * Dmix
  let Y := E ^ 6 * U + E ^ 4 * R ^ 2 * D
  let F := (scale * cutoff)⁻¹
  have ha : 0 < scale := zero_lt_one.trans_le hscale
  have hc : 0 < cutoff := ha.trans_le hscaleCutoff
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hU0 : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hD0 : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
  have hDmix0 : 0 ≤ Dmix := add_nonneg (by positivity) hD0
  have hX : 0 ≤ X := mul_nonneg (by positivity) hDmix0
  have hY : 0 ≤ Y := add_nonneg (mul_nonneg (by positivity) hU0) (mul_nonneg (by positivity) hD0)
  have hF : 0 ≤ F := inv_nonneg.mpr (mul_nonneg ha.le hc.le)
  have hCπ : 0 ≤ Cπ := by dsimp [Cπ]; positivity
  have hsource := norm_sq_finiteAffineResidualSource_high_le_core_energy hM hscale hE hR hlarge hc
    hseparate S hS e hdet he hei center hΨ hΨc hcore
  have hsimple : ‖finitePeriodicSourceTest 1 (affineResidualInputPairs M S)
        (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
      116640 * F * X + 11664 * (M / (scale * cutoff ^ 2)) * X +
        118098000 * (M ^ 3 / (scale ^ 3 * cutoff ^ 2)) * Y := by
    convert hsource using 1 <;> dsimp only [F, X, Y, U, D, Dmix] <;>
      field_simp [ha.ne', hc.ne'] <;> ring
  have hMratio : M / scale ≤ 1 := (div_le_one ha).2 hMscale
  have hM3ratio : M ^ 3 / scale ^ 3 ≤ 1 :=
    (div_le_one (pow_pos ha 3)).2 (pow_le_pow_left₀ hM0 hMscale 3)
  have hinv : (cutoff ^ 2)⁻¹ ≤ F := by
    dsimp only [F]
    apply (inv_le_inv₀ (sq_pos_of_pos hc) (mul_pos ha hc)).2
    exact (mul_le_mul_of_nonneg_right hscaleCutoff hc.le).trans_eq (by ring)
  have hcoef1 : M / (scale * cutoff ^ 2) ≤ F := by
    calc
      _ = (M / scale) * (cutoff ^ 2)⁻¹ := by field_simp [ha.ne'] <;> ring
      _ ≤ (1 : ℝ) * (cutoff ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hMratio (by positivity)
      _ ≤ F := by simpa using hinv
  have hcoef2 : M ^ 3 / (scale ^ 3 * cutoff ^ 2) ≤ F := by
    calc
      _ = (M ^ 3 / scale ^ 3) * (cutoff ^ 2)⁻¹ := by field_simp [ha.ne'] <;> ring
      _ ≤ (1 : ℝ) * (cutoff ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hM3ratio (by positivity)
      _ ≤ F := by simpa using hinv
  have hsourceF : ‖finitePeriodicSourceTest 1 (affineResidualInputPairs M S)
        (affineResidualSourceKernel scale e center Ψ)‖ ^ 2 ≤
      F * (128304 * X + 118098000 * Y) := by
    have h1 := mul_le_mul_of_nonneg_right hcoef1 (show 0 ≤ 11664 * X by positivity)
    have h2 := mul_le_mul_of_nonneg_right hcoef2 (show 0 ≤ 118098000 * Y by positivity)
    nlinarith only [hsimple, h1, h2]
  have henergy : 128304 * X + 118098000 * Y ≤ 2 * affineResidualTestEnergy E R Ψ := by
    have hU : 0 ≤ E ^ 6 * (Ufull - U) := by
      have heq : Ufull - U = 2 * (∫ y, ‖Ψ y‖) ^ 2 := by dsimp only [Ufull]; ring
      rw [heq]
      positivity
    have hD : 0 ≤ E ^ 4 * R ^ 2 * (Dmix - D) := by
      have heq : Dmix - D = 2 * (∫ y, ‖fderiv ℝ Ψ y‖) ^ 2 := by dsimp only [Dmix]; ring
      rw [heq]
      positivity
    have hC : 0 ≤ Cπ * X := mul_nonneg hCπ hX
    have henergyEq : affineResidualTestEnergy E R Ψ =
        2 * ((729 * Cπ + 29160) * X +
          36 * (162 * X + 1640250 * (E ^ 6 * Ufull + E ^ 4 * R ^ 2 * Dmix))) := by
      dsimp only [affineResidualTestEnergy, Cπ, X, Ufull, U, Dmix, D]
      ring
    rw [henergyEq]
    dsimp only [Y] at *
    nlinarith only [hX, hY, hU, hD, hC]
  calc
    _ ≤ F * (128304 * X + 118098000 * Y) := hsourceF
    _ ≤ F * (2 * affineResidualTestEnergy E R Ψ) := mul_le_mul_of_nonneg_left henergy hF
    _ = _ := by dsimp only [F]; rw [div_eq_mul_inv]; ring

end NavierStokes
