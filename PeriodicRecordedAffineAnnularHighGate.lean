import PeriodicRecordedAffineAnnularBoundary
import PeriodicAffineOwnedSmoothGateSections

namespace NavierStokes

/-- Moving the smooth output gate onto the finite Fourier detector gives
    zero correction there and the full correction on its complement. -/
theorem periodicBandPairing_projectionCorrection_eq_complement
    (S : Finset WaveVector) (v error : WaveVector → ComplexVelocity) (gate : WaveVector → ℂ)
    (hzero : ∀ q ∈ S, gate q • error q = 0) :
    periodicBandPairing S (fun q => gate q • v q) error = 0 ∧
      periodicBandPairing S (fun q => (1 - gate q) • v q) error = periodicBandPairing S v error := by
  constructor
  · unfold periodicBandPairing
    apply Finset.sum_eq_zero
    intro q hq
    rcases smul_eq_zero.mp (hzero q hq) with hg | he
    · simp only [hg, zero_smul, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
    · simp only [he, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  · unfold periodicBandPairing
    apply Finset.sum_congr rfl
    intro q hq
    rcases smul_eq_zero.mp (hzero q hq) with hg | he
    · simp only [hg, sub_zero, one_smul]
    · simp only [he, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

/-- The smooth high output gate removes both hard-projection corrections
    when its support lies in the buffered physical annulus. The complementary
    gate retains the complete signed correction. -/
theorem periodicTerminalAnnular_smoothHighGate_cancels_projectionErrors
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector) (cover : Finset ℤ)
    {Mchart P R : ℝ} (hM : 0 ≤ Mchart) (hBuffer : Mchart ≤ min (P / 8) (32 * R))
    (hO : ∀ q, q ∈ O ↔ P / 8 ≤ frequencyMagnitude q ∧ frequencyMagnitude q ≤ 64 * R)
    (rawHigh : WaveVector → ComplexVelocity) :
    let low := cover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
    let gate := periodicDyadicOutputMultiplier (cover \ low)
    let lowError := periodicTerminalAnnularLowCommutatorModes O
      (velocityFourierCoeff (periodicLowFrequencyVelocity Mchart w)) (velocityFourierCoeff w)
    let highError (q : WaveVector) := rawHigh q - if q ∈ O then rawHigh q else 0
    (∀ q, gate q ≠ 0 → frequencyMagnitude q ≤ 32 * R) →
    ∀ q, gate q • lowError q = 0 ∧ gate q • highError q = 0 ∧
      lowError q + highError q = (1 - gate q) • (lowError q + highError q) := by
  classical
  intro low gate lowError highError hcap q
  have hzero : gate q • lowError q = 0 ∧ gate q • highError q = 0 := by
    by_cases hg : gate q = 0
    · simp only [hg, zero_smul, and_self]
    have hgP : P / 4 < frequencyMagnitude q :=
      lt_of_not_ge fun h => hg ((periodicDyadicOutputMultiplier_split_collar cover P).2.2.2.2 q h)
    have hLo := hBuffer.trans (min_le_left _ _)
    have hHi := hBuffer.trans (min_le_right _ _)
    have hfreq := hcap q hg
    have hIntLo : P / 8 + Mchart ≤ frequencyMagnitude q := by linarith only [hLo, hgP]
    have hIntHi : frequencyMagnitude q + Mchart ≤ 64 * R := by linarith only [hHi, hfreq]
    have hl : lowError q = 0 := periodicTerminalAnnularLowCommutatorModes_eq_zero_on_buffered_annulus
      hw O hM hO q hIntLo hIntHi
    have hq : q ∈ O := (hO q).mpr ⟨by linarith only [hIntLo, hM], by linarith only [hIntHi, hM]⟩
    have hh : highError q = 0 := by simp only [highError, if_pos hq, sub_self]
    simp only [hl, hh, smul_zero, and_self]
  refine ⟨hzero.1, hzero.2, ?_⟩
  rw [sub_smul, one_smul, smul_add, hzero.1, hzero.2, add_zero, sub_zero]

/-- The padded smooth high output cover in the retained convection
    construction supplies the required frequency buffer on the same gate. -/
theorem exists_owned_smoothHighGate_cancels_annularProjectionErrors
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) {M Mchart P R : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hP : 0 < P)
    (hChart : 0 ≤ Mchart) (hBuffer : Mchart ≤ min (P / 8) (32 * R)) :
    ∃ (cover : Finset ℤ) (E : Finset WaveVector),
      let D := affineRetainedInputModes M (4 * R)
      let O := (annularCutoffModes (64 * R)).filter (fun q => P / 8 ≤ frequencyMagnitude q)
      let low := cover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
      let gate := periodicDyadicOutputMultiplier (cover \ low)
      let lowError := periodicTerminalAnnularLowCommutatorModes O
        (velocityFourierCoeff (periodicLowFrequencyVelocity Mchart w)) (velocityFourierCoeff w)
      (0 : WaveVector) ∉ E ∧ D ⊆ E ∧
      (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E ∧ periodicDyadicOutputMultiplier cover (n + m) = 1) ∧
      (∀ q ∉ E, gate q = 0) ∧
      (∀ q, gate q ≠ 0 → P / 4 < frequencyMagnitude q ∧ frequencyMagnitude q ≤ 32 * R) ∧
      ∀ (rawHigh : WaveVector → ComplexVelocity) (q : WaveVector),
        let highError := rawHigh q - if q ∈ O then rawHigh q else 0
        gate q • lowError q = 0 ∧ gate q • highError = 0 ∧
        lowError q + highError = (1 - gate q) • (lowError q + highError) := by
  classical
  obtain ⟨cover, E, hWindow, hE₀, hD, hCover, hSupport, _, _⟩ :=
    exists_owned_smoothOutput_paddedSections_and_active_window (P := P) hM hR
  refine ⟨cover, E, hE₀, hD, hCover, hSupport, hWindow, ?_⟩
  let O := (annularCutoffModes (64 * R)).filter (fun q => P / 8 ≤ frequencyMagnitude q)
  have hO (q : WaveVector) : q ∈ O ↔ P / 8 ≤ frequencyMagnitude q ∧ frequencyMagnitude q ≤ 64 * R := by
    simp only [O, Finset.mem_filter, mem_annularCutoffModes]
    constructor
    · rintro ⟨⟨_, hhigh⟩, hlow⟩
      exact ⟨hlow, hhigh⟩
    · rintro ⟨hlow, hhigh⟩
      refine ⟨⟨?_, hhigh⟩, hlow⟩
      intro hz
      subst q
      simp only [frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hlow
      linarith only [hP, hlow]
  intro rawHigh
  exact periodicTerminalAnnular_smoothHighGate_cancels_projectionErrors hw O cover hChart hBuffer
    hO rawHigh (fun q hq => (hWindow q hq).2)

end NavierStokes
