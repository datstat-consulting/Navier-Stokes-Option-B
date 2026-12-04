import PeriodicAffineMixedSourceBound

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- A pointwise mixed-profile bound controls the entire affine finite
    source test, with no exclusion of zero output. -/
theorem norm_sq_finiteAffineSource_le_pointwise_mixed_profiles
    {M A B C : ℝ} (hM : 1 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (S O : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) (hO : (0 : WaveVector) ∉ O)
    (H : PeriodicSourceIndex → ℂ) (Zout Zlow : WaveVector → ℝ)
    (hZout : ∀ k, 0 ≤ Zout k) (hZlow : ∀ k ∈ S, 0 ≤ Zlow k)
    (hOcover : ∀ z ∈ affineResidualInputPairs M S, z.1.1 + z.2.1 ≠ 0 → z.1.1 + z.2.1 ∈ O)
    (hH : ∀ z ∈ affineResidualInputPairs M S,
      ‖H z‖ ≤ A * Zout (z.1.1 + z.2.1) +
        (B + C * frequencyMagnitude z.1.1) * Zlow z.2.1) :
    ‖finitePeriodicSourceTest 1 (affineResidualInputPairs M S) H‖ ^ 2 ≤
      2 * ((9 * (A * Zout 0) ^ 2 * ((((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)) +
          360 * A ^ 2 * ∑ k ∈ O, Zout k ^ 2 / frequencyMagnitude k) +
        18 * (B ^ 2 * (2 * M) + C ^ 2 * (5 * M) ^ 3) *
          ∑ k ∈ S, Zlow k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹) := by
  let Hout (z : PeriodicSourceIndex) : ℂ := (A * Zout (z.1.1 + z.2.1) : ℝ)
  let Hlow (z : PeriodicSourceIndex) : ℂ := ((B + C * frequencyMagnitude z.1.1) * Zlow z.2.1 : ℝ)
  have hout (z : PeriodicSourceIndex) : ‖Hout z‖ = A * Zout (z.1.1 + z.2.1) := by
    simp only [Hout, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA (hZout _))]
  have hlow (z : PeriodicSourceIndex) (hz : z ∈ affineResidualInputPairs M S) :
      ‖Hlow z‖ = (B + C * frequencyMagnitude z.1.1) * Zlow z.2.1 := by
    obtain ⟨_, hz₂⟩ := Finset.mem_product.mp hz
    obtain ⟨hk, _⟩ := Finset.mem_product.mp hz₂
    have hpos : 0 ≤ (B + C * frequencyMagnitude z.1.1) * Zlow z.2.1 :=
      mul_nonneg (add_nonneg hB (mul_nonneg hC (frequencyMagnitude_nonneg _))) (hZlow _ hk)
    simp only [Hlow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  apply norm_sq_finiteAffineSource_le_mixed_profiles hM hA hB hC S O hS hO H Hout Hlow Zout Zlow
    (hZout 0) hZlow hOcover
  · intro z hz
    simpa only [hout z, hlow z hz] using hH z hz
  · intro z hz
    exact (hout z).le
  · intro z hz
    exact (hlow z hz).le

end NavierStokes
