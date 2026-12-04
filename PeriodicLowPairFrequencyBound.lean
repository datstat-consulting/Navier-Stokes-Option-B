import PeriodicChargedHighInputParent

open Set
open scoped Classical

namespace NavierStokes

/-- A packet that is not wholly above a positive floor is contained in
    the fourfold low-frequency enlargement of that floor. -/
theorem ownershipInputPacket_modes_lt_four_floor_of_not_above
    {floor : ℝ} (hfloor : 0 < floor) (j : OwnershipInputPacketIndex)
    (hbelow : ¬ ownershipInputPacketAboveFloor floor j) :
    ∀ n ∈ ownershipInputPacketModes j, frequencyMagnitude n < 4 * floor := by
  classical
  unfold ownershipInputPacketAboveFloor at hbelow
  push Not at hbelow
  obtain ⟨k, hk, hkbelow⟩ := hbelow
  intro n hn
  obtain ⟨j₀ | j₁, i⟩ := j
  · have hn₀ : n = 0 := by simpa [ownershipInputPacketModes] using hn
    rw [hn₀, frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero]
    linarith
  · have hk' : k ∈ periodicDyadicBandModes (j₁.1 : ℤ) := hk
    have hn' : n ∈ periodicDyadicBandModes (j₁.1 : ℤ) := hn
    linarith only [hkbelow, (mem_periodicDyadicBandModes.mp hk').1,
      (mem_periodicDyadicBandModes.mp hn').2]

/-- Two packets that both meet the below-floor alternative can feed only
    outputs below eight times the floor. -/
theorem ownershipLowPair_output_lt_eight_floor
    {floor : ℝ} (hfloor : 0 < floor) (j k : OwnershipInputPacketIndex)
    (hj : ¬ ownershipInputPacketAboveFloor floor j) (hk : ¬ ownershipInputPacketAboveFloor floor k)
    {m n : WaveVector} (hm : m ∈ ownershipInputPacketModes j) (hn : n ∈ ownershipInputPacketModes k) :
    frequencyMagnitude (m + n) < 8 * floor := by
  have hm' := ownershipInputPacket_modes_lt_four_floor_of_not_above hfloor j hj m hm
  have hn' := ownershipInputPacket_modes_lt_four_floor_of_not_above hfloor k hk n hn
  have hadd := frequencyMagnitude_add_le m n
  linarith

end NavierStokes
