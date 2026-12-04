import PeriodicUnboundedSourceProfile
import PeriodicAffineInfiniteFourierSampling

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- Affine sampling controls an unrestricted two-input kernel whose
    coefficient is bounded by an output-frequency profile. -/
theorem exists_affineSampled_periodicSourceTest_bound
    {scale σ : ℝ} (hscale : 1 ≤ scale) (hσ : 0 < σ) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (H : PeriodicSourceIndex → ℂ) (A : ℝ)
    (hH : ∀ z, let k := z.1.1 + z.2.1
      ‖H z‖ ≤ A * frequencyMagnitude k *
        (‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ / frequencyMagnitude k)) :
    ∃ hkernel : Summable (periodicSourceKernelWeight H),
      ‖periodicSourceTest hσ H hkernel‖ ^ 2 ≤
        360 * A ^ 2 * σ ^ 2 *
          (2 * scale ^ 2 * (∫ y, ‖F y‖) ^ 2 + scale ^ 2 * ∫ y, ‖F y‖ ^ 2) := by
  let Z (k : WaveVector) :=
    ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ / frequencyMagnitude k
  have heq (k : WaveVector) : frequencyMagnitude k * Z k ^ 2 =
      ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ ^ 2 / frequencyMagnitude k := by
    dsimp only [Z]
    by_cases hk : frequencyMagnitude k = 0
    · simp [hk]
    · field_simp [hk] <;> ring
  have hZ : Summable (fun k => frequencyMagnitude k * Z k ^ 2) := by
    have h := summable_inv_frequency_affineScalarFourierTest hscale e hdet center corner hF hsupport
    convert h using 1
    funext k
    exact heq k
  have hbound : (∑' k, frequencyMagnitude k * Z k ^ 2) ≤
      2 * scale ^ 2 * (∫ y, ‖F y‖) ^ 2 + scale ^ 2 * ∫ y, ‖F y‖ ^ 2 := by
    have h := tsum_inv_frequency_affineScalarFourierTest_le hscale e hdet center corner hF hsupport
    simpa only [heq] using h
  have hH' : ∀ z, ‖H z‖ ≤ A * frequencyMagnitude (z.1.1 + z.2.1) * Z (z.1.1 + z.2.1) := hH
  let hkernel := summable_periodicSourceKernelWeight_of_output_profile H Z A hZ hH'
  refine ⟨hkernel, ?_⟩
  calc
    _ ≤ 360 * A ^ 2 * σ ^ 2 * ∑' k, frequencyMagnitude k * Z k ^ 2 :=
      norm_sq_periodicSourceTest_le_tsum_output_profile hσ H Z A hZ hH'
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

end NavierStokes
