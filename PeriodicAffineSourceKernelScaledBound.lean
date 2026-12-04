import PeriodicAffineReceiverUniformBound
import PeriodicAffineReceiverScaledBound

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- The affine source coefficient retains its inverse-scale factors. -/
theorem norm_affineResidualSourceKernel_le_scaled
    {a E R N L : ℝ} (ha : 0 < a) (hE : 1 ≤ E) (hR : 0 ≤ R) (hN : 0 ≤ N)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ E)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ E) (center : Space) {Ψ : Space → Space}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hcore : ∀ y ∈ tsupport Ψ, ‖e y‖ ≤ R)
    (htest : (∫ y, (‖Ψ y‖ + ‖fderiv ℝ Ψ y‖)) ≤ L)
    (z : PeriodicSourceIndex) (hn : ‖modePhase z.1.1‖ ≤ N) :
    ‖affineResidualSourceKernel a e center Ψ z‖ ≤
      (a⁻¹ ^ 3 * E ^ 3 * N + a⁻¹ ^ 2 * E ^ 2 * (2 + a⁻¹ * N * R)) * L := by
  let B : Space →L[ℝ] Space := a⁻¹ • e.toContinuousLinearMap
  let g (y : Space) := affineResidualReceiverKernel a e center Ψ z.1.1 z.1.2 y z.2.2 *
    modeCharacter z.2.1 (B y + center)
  let F (y : Space) := ‖Ψ y‖ + ‖fderiv ℝ Ψ y‖
  let C := a⁻¹ ^ 3 * E ^ 3 * N + a⁻¹ ^ 2 * E ^ 2 * (2 + a⁻¹ * N * R)
  have hC : 0 ≤ C := by dsimp only [C]; have hE0 : 0 ≤ E := zero_le_one.trans hE; positivity
  have hQ : Continuous (fun y =>
      (B.comp (fderiv ℝ Ψ y)).comp e.symm.toContinuousLinearMap (basis z.1.2)) :=
    B.continuous.comp ((hΨ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hphase : Continuous (fun y => modePhase z.1.1 (e (Ψ y))) :=
    (modePhase z.1.1).continuous.comp (e.continuous.comp hΨ.continuous)
  have hrem : Continuous (fun y => modeCharacterTaylorRemainder z.1.1 center (center + B y)) := by
    unfold modeCharacterTaylorRemainder
    have hpos : Continuous (fun y : Space => center + B y) := continuous_const.add B.continuous
    exact (((smooth_modeCharacter z.1.1).continuous.comp hpos).sub continuous_const).sub
      (continuous_const.mul ((modePhase z.1.1).continuous.comp (hpos.sub continuous_const)))
  have hchar : Continuous (fun y => modeCharacter z.2.1 (B y + center)) :=
    (smooth_modeCharacter z.2.1).continuous.comp (B.continuous.add continuous_const)
  have hg : Continuous g := by
    dsimp only [g, affineResidualReceiverKernel]
    exact (((continuous_const.mul continuous_const).mul (continuous_const.mul hphase)).add
      ((continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply _).comp hQ))).mul hrem)).mul hchar
  have hgc : HasCompactSupport g := by
    apply hΨc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport Ψ)
    intro y hy
    by_contra h
    apply hy
    simp [g, affineResidualReceiverKernel, image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h]
  have hF : Integrable F :=
    (hΨ.continuous.norm.add (hΨ.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport
      ((hΨc.comp_left norm_zero).add ((hΨc.fderiv (𝕜 := ℝ)).comp_left norm_zero))
  have hpoint (y : Space) : ‖g y‖ ≤ C * F y := by
    dsimp only [g]
    rw [norm_mul, norm_modeCharacter, mul_one]
    exact norm_affineResidualReceiverKernel_le_scaled ha hE hR hN e he hei center Ψ z.1.1 hn z.1.2 z.2.2 y
      (hcore y)
  change ‖∫ y, g y‖ ≤ C * L
  calc
    _ ≤ ∫ y, ‖g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * F y := integral_mono (hg.integrable_of_hasCompactSupport hgc).norm (hF.const_mul C) hpoint
    _ = C * ∫ y, F y := integral_const_mul C F
    _ ≤ C * L := mul_le_mul_of_nonneg_left htest hC

end NavierStokes
