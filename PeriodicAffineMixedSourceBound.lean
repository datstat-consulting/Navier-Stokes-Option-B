import PeriodicMixedSourceProfile

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- A source kernel with sum-frequency and second-input profiles is
    controlled on the entire finite input set, including zero output. -/
theorem norm_sq_finiteAffineSource_le_mixed_profiles
    {M A B C : ℝ} (hM : 1 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (S O : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) (hO : (0 : WaveVector) ∉ O)
    (H Hout Hlow : PeriodicSourceIndex → ℂ) (Zout Zlow : WaveVector → ℝ)
    (hZout : 0 ≤ Zout 0) (hZlow : ∀ k ∈ S, 0 ≤ Zlow k)
    (hOcover : ∀ z ∈ affineResidualInputPairs M S, z.1.1 + z.2.1 ≠ 0 → z.1.1 + z.2.1 ∈ O)
    (hparts : ∀ z ∈ affineResidualInputPairs M S, ‖H z‖ ≤ ‖Hout z‖ + ‖Hlow z‖)
    (hout : ∀ z ∈ affineResidualInputPairs M S, ‖Hout z‖ ≤ A * Zout (z.1.1 + z.2.1))
    (hlow : ∀ z ∈ affineResidualInputPairs M S,
      ‖Hlow z‖ ≤ (B + C * frequencyMagnitude z.1.1) * Zlow z.2.1) :
    ‖finitePeriodicSourceTest 1 (affineResidualInputPairs M S) H‖ ^ 2 ≤
      2 * ((9 * (A * Zout 0) ^ 2 * ((((2 * Real.pi) ^ 2)⁻¹) ^ 2 + 160 / (2 * Real.pi)) +
          360 * A ^ 2 * ∑ k ∈ O, Zout k ^ 2 / frequencyMagnitude k) +
        18 * (B ^ 2 * (2 * M) + C ^ 2 * (5 * M) ^ 3) *
          ∑ k ∈ S, Zlow k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹) := by
  classical
  let J := affineResidualInputPairs M S
  let p (z : PeriodicSourceIndex) := z.1.1 + z.2.1 = 0
  let J₀ := J.filter p
  let J₁ := J.filter fun z => ¬ p z
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    obtain ⟨hn, _⟩ := Finset.mem_product.mp hz₁
    obtain ⟨hk, _⟩ := Finset.mem_product.mp hz₂
    exact ⟨(mem_annularCutoffModes.mp hn).1, fun h => hS (h ▸ hk)⟩
  have hJ₀ (z : PeriodicSourceIndex) (hz : z ∈ J₀) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 :=
    hJ z (Finset.mem_filter.mp hz).1
  have hJ₁ (z : PeriodicSourceIndex) (hz : z ∈ J₁) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 :=
    hJ z (Finset.mem_filter.mp hz).1
  have hzero := norm_sq_finitePeriodicSourceTest_le_zero_output zero_lt_one (mul_nonneg hA hZout)
    J₀ hJ₀ Hout
    (fun z hz => (Finset.mem_filter.mp hz).2)
    (fun z hz => by
      have heq : z.1.1 + z.2.1 = 0 := (Finset.mem_filter.mp hz).2
      simpa only [heq] using hout z (Finset.mem_filter.mp hz).1)
  have hnonzero := norm_sq_finitePeriodicSourceTest_le_nonderivative_output_profile zero_lt_one
    J₁ O hJ₁ hO Hout Zout
    (fun z hz => hOcover z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
    (fun z hz => hout z (Finset.mem_filter.mp hz).1)
  have hlowBound := norm_sq_finiteAffineSource_le_second_profile hM hB hC S hS Hlow Zlow hZlow hlow
  have houtSplit := norm_sq_finitePeriodicSourceTest_filter_split zero_lt_one J hJ Hout p
  have hmain := norm_sq_finitePeriodicSourceTest_le_two_parts zero_lt_one J hJ H Hout Hlow hparts
  simp only [one_pow, mul_one] at hzero hnonzero
  rw [houtSplit] at hmain
  linarith

end NavierStokes
