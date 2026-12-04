import PeriodicAffineSourceKernelProfile

namespace NavierStokes

/-- One component of the derivative part of the affine chart test. -/
noncomputable def affineKernelTestComponent (a : ℝ) (e : Space ≃L[ℝ] Space)
    (Ψ : Space → Space) (j i : Fin 3) (y : Space) : ℂ :=
  (((((a⁻¹ • e.toContinuousLinearMap).comp (fderiv ℝ Ψ y)).comp e.symm.toContinuousLinearMap)
    (basis j)) i : ℂ)

/-- Output-frequency profile of the derivative part of the chart test. -/
noncomputable def affineKernelOutputProfile (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (k : WaveVector) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 3,
    ‖affineScalarFourierTest (a⁻¹ • e.toContinuousLinearMap) center
      (affineKernelTestComponent a e Ψ j i) k‖

/-- The second-input profile combines the constant and first-frequency
    pieces of the affine receiver. -/
noncomputable def affineKernelLowContribution (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (j i : Fin 3) (k : WaveVector) : ℝ :=
  let B := a⁻¹ • e.toContinuousLinearMap
  let Q := affineKernelTestComponent a e Ψ j i
  let P := (B.comp e.symm.toContinuousLinearMap) (basis j)
  ‖(a⁻¹ : ℂ)‖ * ‖affineScalarFourierTest B center Q k‖ +
    3 * ‖(a⁻¹ ^ 2 : ℂ)‖ * ‖(P i : ℂ)‖ *
      (∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => (e (Ψ y) h : ℂ)) k‖) +
    3 * ‖(a⁻¹ : ℂ)‖ *
      (∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => Q y * (B y h : ℂ)) k‖)

noncomputable def affineKernelLowProfile (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (k : WaveVector) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 3, affineKernelLowContribution a e center Ψ j i k

theorem affineKernelOutputProfile_nonneg (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (k : WaveVector) :
    0 ≤ affineKernelOutputProfile a e center Ψ k := by
  unfold affineKernelOutputProfile
  positivity

theorem affineKernelLowContribution_nonneg (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (j i : Fin 3) (k : WaveVector) :
    0 ≤ affineKernelLowContribution a e center Ψ j i k := by
  unfold affineKernelLowContribution
  positivity

theorem affineKernelLowProfile_nonneg (a : ℝ) (e : Space ≃L[ℝ] Space)
    (center : Space) (Ψ : Space → Space) (k : WaveVector) :
    0 ≤ affineKernelLowProfile a e center Ψ k := by
  unfold affineKernelLowProfile
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    affineKernelLowContribution_nonneg a e center Ψ j i k

set_option maxHeartbeats 6000000 in
/-- The mixed profile bound holds for the actual affine source kernel. -/
theorem norm_affineResidualSourceKernel_le_mixed_profile
    (a : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) {Ψ : Space → Space}
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (n k : WaveVector) (j i : Fin 3) :
    ‖affineResidualSourceKernel a e center Ψ ((n, j), (k, i))‖ ≤
      ‖(a⁻¹ : ℂ)‖ * affineKernelOutputProfile a e center Ψ (n + k) +
      (1 + frequencyMagnitude n) * affineKernelLowProfile a e center Ψ k := by
  let B : Space →L[ℝ] Space := a⁻¹ • e.toContinuousLinearMap
  let Q := affineKernelTestComponent a e Ψ j i
  let P := (B.comp e.symm.toContinuousLinearMap) (basis j)
  let c : ℝ := ‖(a⁻¹ : ℂ)‖
  let d : ℝ := ‖(a⁻¹ ^ 2 : ℂ)‖ * ‖(P i : ℂ)‖
  let U : ℝ := ∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => (e (Ψ y) h : ℂ)) k‖
  let V : ℝ := ∑ h : Fin 3, ‖affineScalarFourierTest B center (fun y => Q y * (B y h : ℂ)) k‖
  let W : ℝ := ‖affineScalarFourierTest B center Q k‖
  let X : ℝ := ‖affineScalarFourierTest B center Q (n + k)‖
  let T : ℝ := affineKernelLowContribution a e center Ψ j i k
  have hc : 0 ≤ c := norm_nonneg _
  have hd : 0 ≤ d := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hW : 0 ≤ W := norm_nonneg _
  have hfreq := frequencyMagnitude_nonneg n
  have hX : X ≤ affineKernelOutputProfile a e center Ψ (n + k) := by
    let F (j i : Fin 3) := ‖affineScalarFourierTest B center (affineKernelTestComponent a e Ψ j i) (n + k)‖
    have hi : F j i ≤ ∑ i : Fin 3, F j i := by
      apply Finset.single_le_sum (s := Finset.univ) (f := fun i => F j i) _ (Finset.mem_univ i)
      intro i _
      exact norm_nonneg _
    have hj : (∑ i : Fin 3, F j i) ≤ ∑ j : Fin 3, ∑ i : Fin 3, F j i := by
      apply Finset.single_le_sum (s := Finset.univ) (f := fun j => ∑ i : Fin 3, F j i) _ (Finset.mem_univ j)
      intro j _
      exact Finset.sum_nonneg fun i _ => norm_nonneg _
    exact hi.trans hj
  have hT : T ≤ affineKernelLowProfile a e center Ψ k := by
    unfold affineKernelLowProfile
    exact (Finset.single_le_sum (fun i _ => affineKernelLowContribution_nonneg a e center Ψ j i k)
      (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ =>
        affineKernelLowContribution_nonneg a e center Ψ j i k) (Finset.mem_univ j))
  have hkernel := norm_affineResidualSourceKernel_le_profiles a e center hΨ hΨc n k j i
  change ‖affineResidualSourceKernel a e center Ψ ((n, j), (k, i))‖ ≤
    c * X + c * W + (3 * frequencyMagnitude n) * (d * U + c * V) at hkernel
  have hTformula : T = c * W + 3 * d * U + 3 * c * V := by
    dsimp only [T, affineKernelLowContribution, B, P, Q, c, d, U, V, W]
    ring
  have hlocal : c * W + (3 * frequencyMagnitude n) * (d * U + c * V) ≤
      (1 + frequencyMagnitude n) * T := by
    rw [hTformula]
    have hrem : 0 ≤ 3 * d * U + 3 * c * V + frequencyMagnitude n * (c * W) := by positivity
    nlinarith
  have hout := mul_le_mul_of_nonneg_left hX hc
  have hlow := mul_le_mul_of_nonneg_left hT (by linarith : 0 ≤ 1 + frequencyMagnitude n)
  linarith

end NavierStokes
