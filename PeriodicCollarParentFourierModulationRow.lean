import PeriodicDiscreteConvectionRows

open scoped ENNReal

namespace NavierStokes

set_option maxHeartbeats 3600000 in
/-- In a fixed normalized spatial collar, Gaussian modulation decay is
    square summable at the actual sampled labels with the grid weights.
    The estimate sums all modulations of the selected shell. -/
theorem periodicConvectionCollar_modulation_square_sum_le :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (x : PacketTorus)
      (P : Finset (PeriodicConvectionGridPacket k)) {L : ℝ}, 0 ≤ L →
      (∀ z ∈ P, periodicDyadicScale k * ‖periodicPacketGridPoint z.1 - x‖ ≤ L) →
      let R := periodicDyadicScale k
      periodicConvectionGridAmplitude k ^ 2 * (∑ z ∈ P, 1 / (1 + frequencyMagnitude z.2 / R) ^ (8 : ℕ)) ≤
        C * (1 + L) ^ (8 : ℕ) := by
  obtain ⟨C, hC, hRow⟩ := periodicConvectionGridWeight_sum_inversePow_le
  refine ⟨C, hC, ?_⟩
  intro k hk x P L hL hCollar R
  let d (z : PeriodicConvectionGridPacket k) := periodicPacketMixedDistance R R (x, 0) (periodicConvectionGridPacketPoint k z)
  let σ := periodicConvectionGridAmplitude k
  have hR : 0 < R := periodicDyadicScale_pos k
  have hR₁ : 1 ≤ R := by simpa only [R, periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hk
  have hd (z : PeriodicConvectionGridPacket k) :
      d z = R * ‖periodicPacketGridPoint z.1 - x‖ + frequencyMagnitude z.2 / R := by
    simp only [d, periodicPacketMixedDistance, periodicConvectionGridPacketPoint, periodicConvectionGridPhase,
      norm_sub_rev x, zero_sub, frequencyMagnitude_neg]
  have hd₀ (z : PeriodicConvectionGridPacket k) : 0 ≤ d z :=
    periodicPacketMixedDistance_nonneg hR.le hR.le _ _
  have hCore : σ ^ 2 * (∑ z ∈ P, 1 / (1 + d z) ^ (8 : ℕ)) ≤ C := by
    have hh := hRow k hk hR (le_refl R) hR₁ (x, 0) P
    change ENNReal.ofReal (σ ^ 2) * (∑ z ∈ P, ENNReal.ofReal (1 / (1 + d z) ^ (8 : ℕ))) ≤
      ENNReal.ofReal (C * (R / R) ^ 3) at hh
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => by positivity [hd₀ z]),
      ← ENNReal.ofReal_mul (sq_nonneg σ), div_self hR.ne', one_pow, mul_one] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hh
  have hMaj (z : PeriodicConvectionGridPacket k) (hz : z ∈ P) :
      1 / (1 + frequencyMagnitude z.2 / R) ^ (8 : ℕ) ≤ (1 + L) ^ (8 : ℕ) * (1 / (1 + d z) ^ (8 : ℕ)) := by
    have hq := div_nonneg (frequencyMagnitude_nonneg z.2) hR.le
    have hD : 1 + d z ≤ (1 + L) * (1 + frequencyMagnitude z.2 / R) := by
      rw [hd]
      nlinarith only [hCollar z hz, mul_nonneg hL hq]
    rw [mul_one_div]
    apply (div_le_div_iff₀ (pow_pos (by positivity) _) (pow_pos (by positivity [hd₀ z]) _)).mpr
    rw [one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity [hd₀ z]) hD _
  change σ ^ 2 * _ ≤ _
  calc
    _ ≤ σ ^ 2 * (∑ z ∈ P, (1 + L) ^ (8 : ℕ) * (1 / (1 + d z) ^ (8 : ℕ))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hMaj) (sq_nonneg _)
    _ = (1 + L) ^ (8 : ℕ) * (σ ^ 2 * ∑ z ∈ P, 1 / (1 + d z) ^ (8 : ℕ)) := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hCore (by positivity)).trans_eq (mul_comm _ _)

#print axioms periodicConvectionCollar_modulation_square_sum_le

/-- Summing the weighted Fourier amplitudes of all three polarizations
    in one collar loses only the square root of its sampled coefficient
    power. The modulation weights include the exact grid normalization. -/
theorem periodicConvectionCollar_modulation_weighted_sum_le :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (x : PacketTorus)
      (P : Finset (PeriodicConvectionGridPacket k)) {L : ℝ}, 0 ≤ L →
      (∀ z ∈ P, periodicDyadicScale k * ‖periodicPacketGridPoint z.1 - x‖ ≤ L) →
      ∀ a : PeriodicConvectionGridPacket k → Fin 3 → ℂ,
      let R := periodicDyadicScale k
      (∑ z ∈ P, ∑ j : Fin 3, ‖a z j‖ *
        (periodicConvectionGridAmplitude k / (1 + frequencyMagnitude z.2 / R) ^ (4 : ℕ))) ≤
        C * (1 + L) ^ (4 : ℕ) * Real.sqrt (∑ z ∈ P, ∑ j : Fin 3, ‖a z j‖ ^ 2) := by
  obtain ⟨C, hC, hRow⟩ := periodicConvectionCollar_modulation_square_sum_le
  refine ⟨Real.sqrt (3 * C), Real.sqrt_nonneg _, ?_⟩
  intro k hk x P L hL hCenter a R
  let labels := P ×ˢ (Finset.univ : Finset (Fin 3))
  let A (z : PeriodicConvectionGridPacket k × Fin 3) := ‖a z.1 z.2‖
  let μ (z : PeriodicConvectionGridPacket k) := periodicConvectionGridAmplitude k /
    (1 + frequencyMagnitude z.2 / R) ^ (4 : ℕ)
  let B (z : PeriodicConvectionGridPacket k × Fin 3) := μ z.1
  have hRow' := hRow hk x P hL hCenter
  have hμ (z : PeriodicConvectionGridPacket k) :
      μ z ^ 2 = periodicConvectionGridAmplitude k ^ 2 * (1 / (1 + frequencyMagnitude z.2 / R) ^ (8 : ℕ)) := by
    simp only [μ, div_pow, ← pow_mul, show (4 : ℕ) * 2 = 8 by decide, mul_one_div]
  have hB : (∑ z ∈ labels, B z ^ 2) ≤ 3 * C * (1 + L) ^ (8 : ℕ) := by
    calc
      _ = 3 * (periodicConvectionGridAmplitude k ^ 2 * (∑ z ∈ P, 1 / (1 + frequencyMagnitude z.2 / R) ^ (8 : ℕ))) := by
        simp only [labels, B, Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hμ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hRow' (by norm_num)).trans_eq (by ring)
  have hRoot : Real.sqrt (∑ z ∈ labels, B z ^ 2) ≤ Real.sqrt (3 * C) * (1 + L) ^ (4 : ℕ) := by
    refine (Real.sqrt_le_sqrt hB).trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ 3 * C), show (8 : ℕ) = 4 * 2 by decide, pow_mul,
      Real.sqrt_sq (by positivity)]
  calc
    _ = ∑ z ∈ labels, A z * B z := (Finset.sum_product _ _ _).symm
    _ ≤ Real.sqrt (∑ z ∈ labels, A z ^ 2) * Real.sqrt (∑ z ∈ labels, B z ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt labels A B
    _ ≤ Real.sqrt (∑ z ∈ labels, A z ^ 2) * (Real.sqrt (3 * C) * (1 + L) ^ (4 : ℕ)) :=
      mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg _)
    _ = _ := by simp only [labels, A, Finset.sum_product]; ring

#print axioms periodicConvectionCollar_modulation_weighted_sum_le

end NavierStokes
