import PeriodicAffineBilinearTransposition

open scoped Classical

namespace NavierStokes

/-- If the second input is separated from the low first input, their sum
    remains in the high-frequency region. -/
theorem affineResidualInputPairs_output_ge_of_second_high
    {M cutoff : ℝ} (hseparate : 2 * M ≤ cutoff) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, cutoff ≤ frequencyMagnitude k)
    {z : PeriodicSourceIndex} (hz : z ∈ affineResidualInputPairs M S) :
    cutoff / 2 ≤ frequencyMagnitude (z.1.1 + z.2.1) := by
  obtain ⟨hleft, hright⟩ := Finset.mem_product.mp hz
  have hn := (Finset.mem_product.mp hleft).1
  have hk := (Finset.mem_product.mp hright).1
  have hnM := (mem_annularCutoffModes.mp hn).2
  have hkR := hS z.2.1 hk
  have htri := frequencyMagnitude_sub_le (z.1.1 + z.2.1) z.1.1
  rw [add_sub_cancel_left] at htri
  linarith only [hseparate, hnM, hkR, htri]

/-- The complete output set of the separated two-input test stays above
    half the second-input cutoff. -/
theorem affineResidualInputPairs_outputs_ge_of_second_high
    {M cutoff : ℝ} (hseparate : 2 * M ≤ cutoff) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, cutoff ≤ frequencyMagnitude k) :
    ∀ k ∈ (affineResidualInputPairs M S).image (fun z => z.1.1 + z.2.1),
      cutoff / 2 ≤ frequencyMagnitude k := by
  intro k hk
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
  exact affineResidualInputPairs_output_ge_of_second_high hseparate S hS hz

end NavierStokes
