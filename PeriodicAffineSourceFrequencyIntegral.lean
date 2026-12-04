import PeriodicAffineSourceFrequencySplit

open MeasureTheory Set

namespace NavierStokes

/-- The Fourier transform of a scalar chart test, sampled at the physical
    lattice frequency. -/
noncomputable def affineScalarFourierTest (B : Space →L[ℝ] Space) (center : Space)
    (F : Space → ℂ) (k : WaveVector) : ℂ :=
  ∫ y, F y * modeCharacter k (B y + center)

set_option maxHeartbeats 3000000 in
/-- Exact frequency decomposition of the affine source kernel. The
    coefficients multiplying the second-input transforms retain their
    dependence on the first input frequency. -/
theorem affineResidualSourceKernel_eq_frequency_split
    (a : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) {Ψ : Space → Space}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (n k : WaveVector) (j i : Fin 3) :
    let B := a⁻¹ • e.toContinuousLinearMap
    let P := (B.comp e.symm.toContinuousLinearMap) (basis j)
    let Q (y : Space) := (((B.comp (fderiv ℝ Ψ y)).comp e.symm.toContinuousLinearMap) (basis j) i : ℂ)
    affineResidualSourceKernel a e center Ψ ((n, j), (k, i)) =
      (a⁻¹ ^ 2 : ℂ) * (P i : ℂ) * modeCharacter n center *
        affineScalarFourierTest B center (fun y => modePhase n (e (Ψ y))) k +
      (a⁻¹ : ℂ) * affineScalarFourierTest B center Q (n + k) -
      (a⁻¹ : ℂ) * modeCharacter n center * affineScalarFourierTest B center Q k -
      (a⁻¹ : ℂ) * modeCharacter n center *
        affineScalarFourierTest B center (fun y => Q y * modePhase n (B y)) k := by
  dsimp only
  let B : Space →L[ℝ] Space := a⁻¹ • e.toContinuousLinearMap
  let P := (B.comp e.symm.toContinuousLinearMap) (basis j)
  let Q (y : Space) : ℂ := (((B.comp (fderiv ℝ Ψ y)).comp e.symm.toContinuousLinearMap) (basis j) i : ℂ)
  let F₁ (y : Space) := (a⁻¹ ^ 2 : ℂ) * (P i : ℂ) * modeCharacter n center *
    modePhase n (e (Ψ y)) * modeCharacter k (B y + center)
  let F₂ (y : Space) := (a⁻¹ : ℂ) * Q y * modeCharacter (n + k) (B y + center)
  let F₃ (y : Space) := (a⁻¹ : ℂ) * Q y * modeCharacter n center * modeCharacter k (B y + center)
  let F₄ (y : Space) := (a⁻¹ : ℂ) * Q y * modeCharacter n center * modePhase n (B y) *
    modeCharacter k (B y + center)
  have hQ : Continuous Q := by
    dsimp only [Q]
    exact Complex.continuous_ofReal.comp ((continuous_apply i).comp
      (B.continuous.comp ((hΨ.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
  have hphase : Continuous (fun y => modePhase n (e (Ψ y))) :=
    (modePhase n).continuous.comp (e.continuous.comp hΨ.continuous)
  have hphaseB : Continuous (fun y => modePhase n (B y)) := (modePhase n).continuous.comp B.continuous
  have hchar (m : WaveVector) : Continuous (fun y => modeCharacter m (B y + center)) :=
    (smooth_modeCharacter m).continuous.comp (B.continuous.add continuous_const)
  have hIntegrable (F : Space → ℂ) (hcont : Continuous F)
      (hzero : ∀ y ∉ tsupport Ψ, F y = 0) : Integrable F := by
    apply hcont.integrable_of_hasCompactSupport
    apply hΨc.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun y hy => by
      by_contra h
      exact hy (hzero y h)) (isClosed_tsupport Ψ)
  have h₁ : Integrable F₁ := hIntegrable F₁
    (((continuous_const.mul continuous_const).mul continuous_const).mul hphase |>.mul (hchar k))
    (fun y hy => by simp [F₁, image_eq_zero_of_notMem_tsupport hy])
  have h₂ : Integrable F₂ := hIntegrable F₂ ((continuous_const.mul hQ).mul (hchar (n + k)))
    (fun y hy => by simp [F₂, Q, fderiv_of_notMem_tsupport ℝ hy])
  have h₃ : Integrable F₃ := hIntegrable F₃ (((continuous_const.mul hQ).mul continuous_const).mul (hchar k))
    (fun y hy => by simp [F₃, Q, fderiv_of_notMem_tsupport ℝ hy])
  have h₄ : Integrable F₄ := hIntegrable F₄ ((((continuous_const.mul hQ).mul continuous_const).mul hphaseB).mul (hchar k))
    (fun y hy => by simp [F₄, Q, fderiv_of_notMem_tsupport ℝ hy])
  change (∫ y, affineResidualReceiverKernel a e center Ψ n j y i * modeCharacter k (B y + center)) = _
  have heq (y : Space) : affineResidualReceiverKernel a e center Ψ n j y i * modeCharacter k (B y + center) =
      F₁ y + F₂ y - F₃ y - F₄ y := by
    simpa only [F₁, F₂, F₃, F₄, B, P, Q] using
      affineResidualSourceIntegrand_eq_frequency_split a e center Ψ n k j i y
  simp_rw [heq]
  have hint : (∫ y, F₁ y + F₂ y - F₃ y - F₄ y) =
      (∫ y, F₁ y) + (∫ y, F₂ y) - (∫ y, F₃ y) - (∫ y, F₄ y) := by
    have hA := integral_add h₁ h₂
    have hB := integral_sub (h₁.add h₂) h₃
    have hC := integral_sub ((h₁.add h₂).sub h₃) h₄
    simp only [Pi.add_apply, Pi.sub_apply] at hA hB hC
    rw [hC, hB, hA]
  rw [hint]
  have hI₁ : (∫ y, F₁ y) = (a⁻¹ ^ 2 : ℂ) * (P i : ℂ) * modeCharacter n center *
      affineScalarFourierTest B center (fun y => modePhase n (e (Ψ y))) k := by
    unfold affineScalarFourierTest
    calc
      _ = ∫ y, ((a⁻¹ ^ 2 : ℂ) * (P i : ℂ) * modeCharacter n center) *
          (modePhase n (e (Ψ y)) * modeCharacter k (B y + center)) := by
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp only [F₁]
        ring
      _ = _ := integral_const_mul _ _
  have hI₂ : (∫ y, F₂ y) = (a⁻¹ : ℂ) * affineScalarFourierTest B center Q (n + k) := by
    unfold affineScalarFourierTest
    calc
      _ = ∫ y, (a⁻¹ : ℂ) * (Q y * modeCharacter (n + k) (B y + center)) := by
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp only [F₂]
        ring
      _ = _ := integral_const_mul _ _
  have hI₃ : (∫ y, F₃ y) = (a⁻¹ : ℂ) * modeCharacter n center *
      affineScalarFourierTest B center Q k := by
    unfold affineScalarFourierTest
    calc
      _ = ∫ y, ((a⁻¹ : ℂ) * modeCharacter n center) * (Q y * modeCharacter k (B y + center)) := by
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp only [F₃]
        ring
      _ = _ := integral_const_mul _ _
  have hI₄ : (∫ y, F₄ y) = (a⁻¹ : ℂ) * modeCharacter n center *
      affineScalarFourierTest B center (fun y => Q y * modePhase n (B y)) k := by
    unfold affineScalarFourierTest
    calc
      _ = ∫ y, ((a⁻¹ : ℂ) * modeCharacter n center) *
          (Q y * modePhase n (B y) * modeCharacter k (B y + center)) := by
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp only [F₄]
        ring
      _ = _ := integral_const_mul _ _
  rw [hI₁, hI₂, hI₃, hI₄]

end NavierStokes
