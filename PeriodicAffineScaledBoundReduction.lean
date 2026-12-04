import PeriodicDynamicAffineSubsetScaled

open MeasureTheory Set

namespace NavierStokes

/-- The explicit test bound factors into a structural constant and the
    square root of the frequency weight divided by the root scale. -/
theorem affineMovingScaledTestBound_eq_factor
    {a M E R L duration : ℝ} (ha : 0 < a) (S : Finset WaveVector) :
    affineMovingScaledTestBound a M E R L duration S =
      1 + (E ^ 2 * L * Real.sqrt duration *
        (Real.sqrt (∑ z ∈ affineResidualInputPairs M S,
          (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹) / a)) *
        (2 + 3 * (M / a) * (E + R)) := by
  unfold affineMovingScaledTestBound
  field_simp [ha.ne']
  <;> ring

/-- A linear root-scale bound on the square root of the frequency weight
    gives a source-test bound independent of the root and finite list. -/
theorem affineMovingScaledTestBound_le_of_frequency_weight
    {a M E R L duration K : ℝ} (ha : 1 ≤ a) (hM : 0 ≤ M) (hMa : M ≤ a)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hduration : 0 ≤ duration) (hK : 0 ≤ K)
    (S : Finset WaveVector)
    (hweight : (∑ z ∈ affineResidualInputPairs M S,
      (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹) ≤ (K * a) ^ 2) :
    affineMovingScaledTestBound a M E R L duration S ≤
      1 + E ^ 2 * L * Real.sqrt duration * K * (2 + 3 * (E + R)) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hweightSqrt : Real.sqrt (∑ z ∈ affineResidualInputPairs M S,
      (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹) ≤ K * a := by
    calc
      _ ≤ Real.sqrt ((K * a) ^ 2) := Real.sqrt_le_sqrt hweight
      _ = K * a := Real.sqrt_sq (mul_nonneg hK ha0.le)
  have hratioWeight : Real.sqrt (∑ z ∈ affineResidualInputPairs M S,
      (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹) / a ≤ K := by
    apply (div_le_iff₀ ha0).mpr
    simpa only [mul_comm] using hweightSqrt
  have hratioM : M / a ≤ 1 := (div_le_one ha0).mpr hMa
  rw [affineMovingScaledTestBound_eq_factor ha0 S]
  gcongr <;> linarith

end NavierStokes
