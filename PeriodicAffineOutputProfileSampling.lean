import PeriodicAffineFourierSampling
import PeriodicAffineKernelMixedProfile

open MeasureTheory Set

namespace NavierStokes

private theorem sq_sum_fin_three_le (u : Fin 3 → ℝ) :
    (∑ i : Fin 3, u i) ^ 2 ≤ 3 * ∑ i : Fin 3, u i ^ 2 := by
  simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) u (fun _ => (1 : ℝ))

set_option maxHeartbeats 6000000 in
/-- The squared sum of nine affine test profiles is bounded by their
    chart-space squared norms with the exact cubic sampling factor. -/
theorem sum_sq_affineScalarFourierTest_family_le
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) (F : Fin 3 → Fin 3 → Space → ℂ)
    (hF : ∀ j i, Continuous (F j i))
    (hsupport : ∀ j i, tsupport (F j i) ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Finset WaveVector) :
    (∑ k ∈ K, (∑ j : Fin 3, ∑ i : Fin 3,
      ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center (F j i) k‖) ^ 2) ≤
      9 * ∑ j : Fin 3, ∑ i : Fin 3, (scale ^ 3 * ∫ y, ‖F j i y‖ ^ 2) := by
  let v (k : WaveVector) (j i : Fin 3) :=
    ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center (F j i) k‖
  have hpoint (k : WaveVector) : (∑ j : Fin 3, ∑ i : Fin 3, v k j i) ^ 2 ≤
      9 * ∑ j : Fin 3, ∑ i : Fin 3, v k j i ^ 2 := by
    calc
      _ ≤ 3 * ∑ j : Fin 3, (∑ i : Fin 3, v k j i) ^ 2 := sq_sum_fin_three_le _
      _ ≤ 3 * ∑ j : Fin 3, (3 * ∑ i : Fin 3, v k j i ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => sq_sum_fin_three_le _) (by norm_num)
      _ = 3 * (3 * ∑ j : Fin 3, ∑ i : Fin 3, v k j i ^ 2) := by rw [← Finset.mul_sum]
      _ = _ := by ring
  have hsample (j i : Fin 3) : (∑ k ∈ K, v k j i ^ 2) ≤ scale ^ 3 * ∫ y, ‖F j i y‖ ^ 2 :=
    sum_sq_affineScalarFourierTest_le hscale e hdet center corner (hF j i) (hsupport j i) K
  calc
    _ ≤ ∑ k ∈ K, 9 * ∑ j : Fin 3, ∑ i : Fin 3, v k j i ^ 2 := Finset.sum_le_sum fun k _ => hpoint k
    _ = 9 * ∑ j : Fin 3, ∑ i : Fin 3, ∑ k ∈ K, v k j i ^ 2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hsample j i) (by norm_num)

set_option maxHeartbeats 6000000 in
/-- The output profile of the actual affine receiver satisfies the
    lattice-sampling bound in terms of its chart derivative components. -/
theorem sum_sq_affineKernelOutputProfile_le
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ)
    (hsupport : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Finset WaveVector) :
    (∑ k ∈ K, affineKernelOutputProfile scale e center Ψ k ^ 2) ≤
      9 * ∑ j : Fin 3, ∑ i : Fin 3,
        (scale ^ 3 * ∫ y, ‖affineKernelTestComponent scale e Ψ j i y‖ ^ 2) := by
  let B : Space →L[ℝ] Space := scale⁻¹ • e.toContinuousLinearMap
  have hQ (j i : Fin 3) : Continuous (affineKernelTestComponent scale e Ψ j i) := by
    change Continuous (fun y => ((((B.comp (fderiv ℝ Ψ y)).comp e.symm.toContinuousLinearMap) (basis j) i : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp ((continuous_apply i).comp
      (B.continuous.comp ((hΨ.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
  have hQsupport (j i : Fin 3) : tsupport (affineKernelTestComponent scale e Ψ j i) ⊆ tsupport Ψ := by
    apply closure_minimal _ (isClosed_tsupport Ψ)
    intro y hy
    by_contra hn
    apply hy
    simp [affineKernelTestComponent, fderiv_of_notMem_tsupport ℝ hn]
  have h := sum_sq_affineScalarFourierTest_family_le hscale e hdet center corner
    (affineKernelTestComponent scale e Ψ) hQ (fun j i => (hQsupport j i).trans hsupport) K
  simpa only [affineKernelOutputProfile] using h

end NavierStokes
