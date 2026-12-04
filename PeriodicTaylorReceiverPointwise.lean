import PeriodicTaylorReceiverUniformBound

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 1800000 in
/-- A finite real Fourier packet is bounded by the number of retained
    modes times a common coefficient bound. -/
theorem norm_realFourierPacket_le_of_coeff_bound
    (S : Finset WaveVector) (c : WaveVector → ComplexVelocity) {D : ℝ} (hD : 0 ≤ D)
    (hc : ∀ n ∈ S, ∀ i, ‖c n i‖ ≤ D) (x : Space) :
    ‖realFourierPacket S c x‖ ≤ (S.card : ℝ) * D := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hD)).mpr
  intro i
  change |(∑ n ∈ S, c n i * modeCharacter (-n) x).re| ≤ (S.card : ℝ) * D
  calc
    _ ≤ ‖∑ n ∈ S, c n i * modeCharacter (-n) x‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ n ∈ S, ‖c n i * modeCharacter (-n) x‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, D := Finset.sum_le_sum fun n hn => by
      simpa only [norm_mul, norm_modeCharacter, mul_one] using hc n hn i
    _ = _ := by simp [nsmul_eq_mul]

/-- The retained two-low receiver is uniformly bounded in space when
    its coefficients have a common bound, independent of the hull. -/
theorem norm_periodicFloorLowLowReceiver_le_of_coeff_bound
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → ((PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector)) → ℂ)
    (c : WaveVector → ComplexVelocity) {D : ℝ} (hD : 0 ≤ D)
    (hc : ∀ n i, ‖periodicFloorLowLowReceiverCoeff M S N E hE₀ a ha ha₁ w c n i‖ ≤ D)
    (x : Space) :
    ‖periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w c x‖ ≤
      ((annularCutoffModes M).card : ℝ) * D := by
  let low := (retainedRegistryInputModes N E).filter (fun k => frequencyMagnitude k ≤ M)
  have hlow : low ⊆ annularCutoffModes M := by
    intro n hn
    obtain ⟨hnD, hnM⟩ := Finset.mem_filter.mp hn
    have hnE : n ∈ E := Finset.filter_subset _ _ hnD
    exact mem_annularCutoffModes.mpr ⟨fun hz => hE₀ (hz ▸ hnE), hnM⟩
  rw [periodicFloorLowLowReceiver_eq_coeff_packet]
  exact (norm_realFourierPacket_le_of_coeff_bound low _ hD (fun n _ i => hc n i) x).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hlow) hD)

end NavierStokes
