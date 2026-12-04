import PeriodicAffineKernelMixedProfile

namespace NavierStokes

/-- The second-input profile multiplying the first input frequency. -/
noncomputable def affineKernelLinearContribution (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (j i : Fin 3) (k : WaveVector) : ℝ :=
  let B := a⁻¹ • e.toContinuousLinearMap
  let Q := affineKernelTestComponent a e Ψ j i
  let P := (B.comp e.symm.toContinuousLinearMap) (basis j)
  3 * ‖(a⁻¹ ^ 2 : ℂ)‖ * ‖(P i : ℂ)‖ *
      (∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => (e (Ψ y) h : ℂ)) k‖) +
    3 * ‖(a⁻¹ : ℂ)‖ *
      (∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => Q y * (B y h : ℂ)) k‖)

noncomputable def affineKernelLinearProfile (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (k : WaveVector) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 3, affineKernelLinearContribution a e center Ψ j i k

theorem affineKernelLinearContribution_nonneg (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (j i : Fin 3) (k : WaveVector) :
    0 ≤ affineKernelLinearContribution a e center Ψ j i k := by
  unfold affineKernelLinearContribution
  positivity

theorem affineKernelLinearProfile_nonneg (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (k : WaveVector) :
    0 ≤ affineKernelLinearProfile a e center Ψ k := by
  unfold affineKernelLinearProfile
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    affineKernelLinearContribution_nonneg a e center Ψ j i k

private theorem affineKernelOutputProfile_component_le (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (j i : Fin 3) (k : WaveVector) :
    ‖affineScalarFourierTest (a⁻¹ • e.toContinuousLinearMap) center
      (affineKernelTestComponent a e Ψ j i) k‖ ≤ affineKernelOutputProfile a e center Ψ k := by
  let F (j i : Fin 3) := ‖affineScalarFourierTest (a⁻¹ • e.toContinuousLinearMap) center
    (affineKernelTestComponent a e Ψ j i) k‖
  have hi : F j i ≤ ∑ i : Fin 3, F j i := by
    apply Finset.single_le_sum (s := Finset.univ) (f := fun i => F j i) _ (Finset.mem_univ i)
    intro i _
    exact norm_nonneg _
  have hj : (∑ i : Fin 3, F j i) ≤ ∑ j : Fin 3, ∑ i : Fin 3, F j i := by
    apply Finset.single_le_sum (s := Finset.univ) (f := fun j => ∑ i : Fin 3, F j i) _ (Finset.mem_univ j)
    intro j _
    exact Finset.sum_nonneg fun i _ => norm_nonneg _
  exact hi.trans hj

set_option maxHeartbeats 6000000 in
/-- The constant and linear first-frequency contributions are kept
    separate so that their different low-frequency sums are retained. -/
theorem norm_affineResidualSourceKernel_le_separated_profiles
    (a : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) {Ψ : Space → Space}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (n k : WaveVector) (j i : Fin 3) :
    ‖affineResidualSourceKernel a e center Ψ ((n, j), (k, i))‖ ≤
      ‖(a⁻¹ : ℂ)‖ * affineKernelOutputProfile a e center Ψ (n + k) +
      ‖(a⁻¹ : ℂ)‖ * affineKernelOutputProfile a e center Ψ k +
      frequencyMagnitude n * affineKernelLinearProfile a e center Ψ k := by
  let B : Space →L[ℝ] Space := a⁻¹ • e.toContinuousLinearMap
  let Q := affineKernelTestComponent a e Ψ j i
  let P := (B.comp e.symm.toContinuousLinearMap) (basis j)
  let c : ℝ := ‖(a⁻¹ : ℂ)‖
  let d : ℝ := ‖(a⁻¹ ^ 2 : ℂ)‖ * ‖(P i : ℂ)‖
  let U : ℝ := ∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => (e (Ψ y) h : ℂ)) k‖
  let V : ℝ := ∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => Q y * (B y h : ℂ)) k‖
  let W : ℝ := ‖affineScalarFourierTest B center Q k‖
  let X : ℝ := ‖affineScalarFourierTest B center Q (n + k)‖
  have hX : X ≤ affineKernelOutputProfile a e center Ψ (n + k) :=
    affineKernelOutputProfile_component_le a e center Ψ j i (n + k)
  have hW : W ≤ affineKernelOutputProfile a e center Ψ k :=
    affineKernelOutputProfile_component_le a e center Ψ j i k
  have hT : affineKernelLinearContribution a e center Ψ j i k ≤ affineKernelLinearProfile a e center Ψ k := by
    unfold affineKernelLinearProfile
    exact (Finset.single_le_sum (fun i _ => affineKernelLinearContribution_nonneg a e center Ψ j i k)
      (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ =>
        affineKernelLinearContribution_nonneg a e center Ψ j i k) (Finset.mem_univ j))
  have hTformula : affineKernelLinearContribution a e center Ψ j i k = 3 * d * U + 3 * c * V := by
    dsimp only [affineKernelLinearContribution, B, P, Q, c, d, U, V]
    ring
  have hkernel := norm_affineResidualSourceKernel_le_profiles a e center hΨ hΨc n k j i
  change ‖affineResidualSourceKernel a e center Ψ ((n, j), (k, i))‖ ≤
    c * X + c * W + (3 * frequencyMagnitude n) * (d * U + c * V) at hkernel
  have hout := mul_le_mul_of_nonneg_left hX (norm_nonneg (a⁻¹ : ℂ))
  have hconst := mul_le_mul_of_nonneg_left hW (norm_nonneg (a⁻¹ : ℂ))
  have hlinear := mul_le_mul_of_nonneg_left hT (frequencyMagnitude_nonneg n)
  rw [hTformula] at hlinear
  nlinarith

end NavierStokes
