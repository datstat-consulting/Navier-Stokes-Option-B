import PeriodicCoreRestrictedSource

open MeasureTheory Set

namespace NavierStokes

/-- Restricting the ordered inputs preserves the full-source output-band
    bound, with no assumption that either input support is finite. -/
theorem norm_sq_periodicRestrictedConvectionSourceTest_le_of_output_band {scale R B : ℝ}
    (hscale : 0 < scale) (hR : 0 ≤ R) (O : Finset WaveVector) (hO : 0 ∉ O)
    (v : WaveVector → ComplexVelocity) (S : Set PeriodicSourceIndex)
    (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (hv : scale ^ 3 * (∑ k ∈ O, ‖v k‖ ^ 2) ≤ B ^ 2) :
    ‖periodicRestrictedConvectionSourceTest hscale O hO v S‖ ^ 2 ≤ 360 * R * B ^ 2 := by
  calc
    _ ≤ 360 * scale ^ 2 * ∑ k ∈ O, frequencyMagnitude k * ‖v k‖ ^ 2 :=
      norm_sq_periodicRestrictedConvectionSourceTest_le hscale O hO v S
    _ ≤ 360 * scale ^ 2 * ∑ k ∈ O, R * scale * ‖v k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_right (hband k hk) (sq_nonneg _)) (by positivity)
    _ = 360 * R * (scale ^ 3 * ∑ k ∈ O, ‖v k‖ ^ 2) := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

end NavierStokes
