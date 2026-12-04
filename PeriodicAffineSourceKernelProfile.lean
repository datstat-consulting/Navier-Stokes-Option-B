import PeriodicAffineSourcePhaseProfile

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- The affine source kernel is controlled by one sum-frequency profile
    and three second-frequency chart profiles. -/
theorem norm_affineResidualSourceKernel_le_profiles
    (a : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) {Ψ : Space → Space}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (n k : WaveVector) (j i : Fin 3) :
    let B := a⁻¹ • e.toContinuousLinearMap
    let P := (B.comp e.symm.toContinuousLinearMap) (basis j)
    let Q (y : Space) := (((B.comp (fderiv ℝ Ψ y)).comp e.symm.toContinuousLinearMap) (basis j) i : ℂ)
    ‖affineResidualSourceKernel a e center Ψ ((n, j), (k, i))‖ ≤
      ‖(a⁻¹ : ℂ)‖ * ‖affineScalarFourierTest B center Q (n + k)‖ +
      ‖(a⁻¹ : ℂ)‖ * ‖affineScalarFourierTest B center Q k‖ +
      (3 * frequencyMagnitude n) *
        (‖(a⁻¹ ^ 2 : ℂ)‖ * ‖(P i : ℂ)‖ *
          (∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => (e (Ψ y) h : ℂ)) k‖) +
         ‖(a⁻¹ : ℂ)‖ *
          (∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => Q y * (B y h : ℂ)) k‖)) := by
  dsimp only
  let B : Space →L[ℝ] Space := a⁻¹ • e.toContinuousLinearMap
  let P := (B.comp e.symm.toContinuousLinearMap) (basis j)
  let Q (y : Space) : ℂ := (((B.comp (fderiv ℝ Ψ y)).comp e.symm.toContinuousLinearMap) (basis j) i : ℂ)
  have hQ : Continuous Q := by
    dsimp only [Q]
    exact Complex.continuous_ofReal.comp ((continuous_apply i).comp
      (B.continuous.comp ((hΨ.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
  have hQc : HasCompactSupport Q := by
    apply hΨc.mono'
    intro y hy
    by_contra hz
    exact hy (by simp [Q, fderiv_of_notMem_tsupport ℝ hz])
  have hfirst (h : Fin 3) : HasCompactSupport (fun y => (1 : ℂ) * (e (Ψ y) h : ℂ)) := by
    apply hΨc.mono'
    intro y hy
    by_contra hz
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hz])
  have hsecond (h : Fin 3) : HasCompactSupport (fun y => Q y * (B y h : ℂ)) := by
    apply hQc.mono'
    intro y hy
    by_contra hz
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hz])
  have hphase₁ := norm_affineScalarFourierTest_phase_le B center n k
    (F := fun _ => (1 : ℂ)) (V := fun y => e (Ψ y)) continuous_const (e.continuous.comp hΨ.continuous) hfirst
  simp only [one_mul] at hphase₁
  have hphase₂ := norm_affineScalarFourierTest_phase_le B center n k
    (F := Q) (V := fun y => B y) hQ B.continuous hsecond
  let U := affineScalarFourierTest B center (fun y => modePhase n (e (Ψ y))) k
  let V := affineScalarFourierTest B center Q (n + k)
  let W := affineScalarFourierTest B center Q k
  let X := affineScalarFourierTest B center (fun y => Q y * modePhase n (B y)) k
  let c : ℂ := a⁻¹
  let d : ℂ := (a⁻¹ ^ 2 : ℂ) * (P i : ℂ)
  let χ := modeCharacter n center
  have hχ : ‖χ‖ = 1 := norm_modeCharacter _ _
  have hsplit : affineResidualSourceKernel a e center Ψ ((n, j), (k, i)) =
      d * χ * U + c * V - c * χ * W - c * χ * X := by
    simpa only [B, P, Q, U, V, W, X, c, d, χ, mul_assoc] using
      affineResidualSourceKernel_eq_frequency_split a e center hΨ hΨc n k j i
  rw [hsplit]
  calc
    _ ≤ ‖d * χ * U + c * V - c * χ * W‖ + ‖c * χ * X‖ := norm_sub_le _ _
    _ ≤ (‖d * χ * U + c * V‖ + ‖c * χ * W‖) + ‖c * χ * X‖ := by
      have h := norm_sub_le (d * χ * U + c * V) (c * χ * W)
      linarith
    _ ≤ ‖d * χ * U‖ + ‖c * V‖ + ‖c * χ * W‖ + ‖c * χ * X‖ := by
      have h := norm_add_le (d * χ * U) (c * V)
      linarith
    _ = ‖d‖ * ‖U‖ + ‖c‖ * ‖V‖ + ‖c‖ * ‖W‖ + ‖c‖ * ‖X‖ := by
      simp only [norm_mul, hχ, mul_one]
    _ ≤ ‖d‖ * (3 * frequencyMagnitude n *
        (∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => (e (Ψ y) h : ℂ)) k‖)) +
        ‖c‖ * ‖V‖ + ‖c‖ * ‖W‖ + ‖c‖ * (3 * frequencyMagnitude n *
        (∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => Q y * (B y h : ℂ)) k‖)) := by
      gcongr
    _ = _ := by simp only [c, d, V, W, norm_mul]; ring

end NavierStokes
