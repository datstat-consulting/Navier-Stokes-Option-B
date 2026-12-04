import PeriodicAffineInverseFrequencySampling

open MeasureTheory Set

namespace NavierStokes

/-- Every finite selection, including the zero mode, has the same
    inverse-frequency sampling bound. -/
theorem sum_inv_frequency_affineScalarFourierTest_le_all
    {scale : ℝ} (hscale : 1 ≤ scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (K : Finset WaveVector) :
    (∑ k ∈ K, ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ ^ 2 /
      frequencyMagnitude k) ≤
      2 * scale ^ 2 * (∫ y, ‖F y‖) ^ 2 + scale ^ 2 * ∫ y, ‖F y‖ ^ 2 := by
  classical
  let g (k : WaveVector) :=
    ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ ^ 2 / frequencyMagnitude k
  have hzero : g 0 = 0 := by simp [g, frequencyMagnitude, waveLengthSq]
  have heq : (∑ k ∈ K, g k) = ∑ k ∈ K.erase 0, g k := by
    symm
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro k hk hknot
    have hkzero : k = 0 := by
      by_contra hne
      exact hknot (Finset.mem_erase.mpr ⟨hne, hk⟩)
    simpa [hkzero] using hzero
  change (∑ k ∈ K, g k) ≤ _
  rw [heq]
  exact sum_inv_frequency_affineScalarFourierTest_le hscale e hdet center corner hF hsupport
    (K.erase 0) (Finset.notMem_erase _ _)

/-- The affine samples have finite inverse-frequency energy over the full
    physical output lattice. -/
theorem summable_inv_frequency_affineScalarFourierTest
    {scale : ℝ} (hscale : 1 ≤ scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) :
    Summable (fun k : WaveVector =>
      ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ ^ 2 /
        frequencyMagnitude k) := by
  apply summable_of_sum_le (fun k => div_nonneg (sq_nonneg _) (frequencyMagnitude_nonneg k))
  intro K
  exact sum_inv_frequency_affineScalarFourierTest_le_all hscale e hdet center corner hF hsupport K

/-- The full-lattice inverse-frequency energy satisfies the same uniform
    estimate as the finite sampling bounds. -/
theorem tsum_inv_frequency_affineScalarFourierTest_le
    {scale : ℝ} (hscale : 1 ≤ scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {F : Space → ℂ} (hF : Continuous F)
    (hsupport : tsupport F ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) :
    (∑' k : WaveVector, ‖affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center F k‖ ^ 2 /
      frequencyMagnitude k) ≤
      2 * scale ^ 2 * (∫ y, ‖F y‖) ^ 2 + scale ^ 2 * ∫ y, ‖F y‖ ^ 2 :=
  (summable_inv_frequency_affineScalarFourierTest hscale e hdet center corner hF hsupport).tsum_le_of_sum_le
    (fun K => sum_inv_frequency_affineScalarFourierTest_le_all hscale e hdet center corner hF hsupport K)

end NavierStokes
