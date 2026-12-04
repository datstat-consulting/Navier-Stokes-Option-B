import FullConvectionSourceLinearity

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- A normalized output-energy bound controls the output ℓ¹ norm used by
    the shellwise estimate, uniformly in the root scale. -/
theorem sum_norm_annularDetector_le_of_energy
    {scale radius profile : ℝ} (hscale : 1 ≤ scale) (hRadius : 1 ≤ radius) (hprofile : 0 ≤ profile)
    (S : Finset WaveVector) (hS₀ : 0 ∉ S)
    (hband : ∀ k ∈ S, frequencyMagnitude k ≤ radius * scale)
    (v : WaveVector → ComplexVelocity)
    (hv : scale ^ 3 * (∑ k ∈ S, ‖v k‖ ^ 2) ≤ profile ^ 2) :
    (∑ k ∈ S, ‖v k‖) ≤ Real.sqrt ((5 * radius) ^ 3) * profile := by
  have hpos : 0 < scale := zero_lt_one.trans_le hscale
  have hSsub : S ⊆ annularCutoffModes (radius * scale) := by
    intro k hk
    exact mem_annularCutoffModes.mpr ⟨fun h => hS₀ (h ▸ hk), hband k hk⟩
  have hcard : (S.card : ℝ) ≤ (5 * (radius * scale)) ^ 3 :=
    (show (S.card : ℝ) ≤ (annularCutoffModes (radius * scale)).card from
      by exact_mod_cast Finset.card_le_card hSsub).trans
      (annularCutoffModes_card_le (one_le_mul_of_one_le_of_one_le hRadius hscale))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hprofile)
  calc
    _ ≤ (S.card : ℝ) * (∑ k ∈ S, ‖v k‖ ^ 2) := by
      simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq S (fun k => ‖v k‖) (fun _ => (1 : ℝ))
    _ ≤ (5 * (radius * scale)) ^ 3 * (∑ k ∈ S, ‖v k‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = (5 * radius) ^ 3 * (scale ^ 3 * ∑ k ∈ S, ‖v k‖ ^ 2) := by ring
    _ ≤ (5 * radius) ^ 3 * profile ^ 2 := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (Real.sqrt ((5 * radius) ^ 3) * profile) ^ 2 := by
      symm
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (5 * radius) ^ 3)]

/-- The same normalized output-energy bound controls the finite-input
    bilinear source test, uniformly in the input cutoff. -/
theorem norm_physicalConvectionDetectorTest_le_of_energy
    {scale radius profile : ℝ} (hscale : 0 < scale) (hRadius : 0 ≤ radius) (hprofile : 0 ≤ profile)
    (J : Finset PeriodicSourceIndex) (hJ : ∀ z ∈ J, z.1.1 ≠ 0 ∧ z.2.1 ≠ 0)
    (S : Finset WaveVector) (hS₀ : 0 ∉ S)
    (hband : ∀ k ∈ S, frequencyMagnitude k ≤ radius * scale)
    (v : WaveVector → ComplexVelocity)
    (hv : scale ^ 3 * (∑ k ∈ S, ‖v k‖ ^ 2) ≤ profile ^ 2) :
    ‖physicalConvectionDetectorTest J S v‖ ≤ Real.sqrt (360 * radius) * profile / scale := by
  have hweighted : ∑ k ∈ S, frequencyMagnitude k * ‖v k‖ ^ 2 ≤
      (radius * scale) * ∑ k ∈ S, ‖v k‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hband k hk) (sq_nonneg _)
  have htest := norm_sq_finitePeriodicSourceTest_fullConvectionSourceKernel_le zero_lt_one J hJ S hS₀ v
  simp only [one_pow, mul_one] at htest
  have htest' : ‖physicalConvectionDetectorTest J S v‖ ^ 2 ≤
      360 * ((radius * scale) * ∑ k ∈ S, ‖v k‖ ^ 2) :=
    htest.trans (mul_le_mul_of_nonneg_left hweighted (by norm_num))
  have hsq : (scale * ‖physicalConvectionDetectorTest J S v‖) ^ 2 ≤
      (Real.sqrt (360 * radius) * profile) ^ 2 := by
    calc
      _ = scale ^ 2 * ‖physicalConvectionDetectorTest J S v‖ ^ 2 := by ring
      _ ≤ scale ^ 2 * (360 * ((radius * scale) * ∑ k ∈ S, ‖v k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left htest' (sq_nonneg _)
      _ = (360 * radius) * (scale ^ 3 * ∑ k ∈ S, ‖v k‖ ^ 2) := by ring
      _ ≤ (360 * radius) * profile ^ 2 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = (Real.sqrt (360 * radius) * profile) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hn : scale * ‖physicalConvectionDetectorTest J S v‖ ≤ Real.sqrt (360 * radius) * profile :=
    le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hprofile)
  exact (le_div_iff₀ hscale).mpr (by simpa only [mul_comm] using hn)

end NavierStokes
