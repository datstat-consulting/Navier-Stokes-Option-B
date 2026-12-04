import PeriodicAffineOwnedSmoothGateSections
import PeriodicDiscreteConvectionActiveShellPredicate
import PeriodicDiscreteSmoothConvectionBound

open Set

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- Pad the exact smooth work and its sampled gradient work by one common
    finite Fourier section. The output shell interval works for every
    sample list and the two input symbols have the same support there. -/
theorem exists_owned_smoothDyadicGate_sampling_section
    {M R P : ℝ} (hM : 0 < M) (hR : 0 ≤ R) :
    ∃ (Jinput Jcover : Finset ℤ) (E : Finset WaveVector),
      let D := affineRetainedInputModes M (4 * R)
      let Jlow := Jcover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
      let Jhigh := Jcover \ Jlow
      let J : Fin 3 → Finset ℤ := ![Jinput, Jinput, Jhigh]
      let p := periodicSmoothConvectionMultipliers J
      let w (q : WaveVector) := (periodicDyadicOutputMultiplier Jinput q).re
      (∀ q, w q ∈ Icc (0 : ℝ) 1) ∧
      (∀ q, q ≠ 0 → 4 * M ≤ frequencyMagnitude q → frequencyMagnitude q ≤ R → w q = 1) ∧
      (∀ q, w q ≠ 0 → M < frequencyMagnitude q ∧ frequencyMagnitude q < 4 * R) ∧
      (0 : WaveVector) ∉ E ∧ D ⊆ E ∧
      (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 →
        n + m ∈ E ∧ periodicDyadicOutputMultiplier Jcover (n + m) = 1) ∧
      periodicDyadicOutputMultiplier Jcover - periodicDyadicOutputMultiplier Jlow =
        periodicDyadicOutputMultiplier Jhigh ∧
      (∀ i n, n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) ∧
      (∀ i, i ≠ 2 → ∀ n, p i n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) ∧
      (∀ i k, (∃ n ∈ periodicDyadicBandModes k, p i n ≠ 0) → 0 ≤ k ∧ periodicDyadicBandModes k ⊆ E) ∧
      (∀ k, (∃ n ∈ periodicDyadicBandModes k, p 2 n ≠ 0) →
        P / 16 < periodicDyadicScale k ∧ periodicDyadicScale k < 32 * R) := by
  classical
  obtain ⟨Jinput, hw, hOne, hSupport⟩ := exists_periodicDyadicRetainedInputGate (R := R) hM
  obtain ⟨Jcover, E, hE₀, hDE, hSum, hHighPad, hInputBand, hHighBand⟩ :=
    exists_owned_smoothOutput_paddedSections (P := P) hM.le hR
  let D := affineRetainedInputModes M (4 * R)
  let Jlow := Jcover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
  let Jhigh := Jcover \ Jlow
  let wIn := periodicDyadicOutputMultiplier Jinput
  let wHigh := periodicDyadicOutputMultiplier Jhigh
  let J : Fin 3 → Finset ℤ := ![Jinput, Jinput, Jhigh]
  let p := periodicSmoothConvectionMultipliers J
  have hJ (i : Fin 3) : J i = (if i = 2 then Jhigh else Jinput) := by
    fin_cases i <;> rfl
  have hIn (n : WaveVector) (hn : wIn n ≠ 0) : M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R := by
    apply hSupport n
    intro h
    change (wIn n).re = 0 at h
    apply hn
    calc
      wIn n = (↑((wIn n).re) : ℂ) := (periodicDyadicOutputMultiplier_ofReal_re Jinput n).symm
      _ = 0 := by rw [h, Complex.ofReal_zero]
  have hInD (n : WaveVector) (hn : wIn n ≠ 0) : n ∈ D := (mem_affineRetainedInputModes hM.le).mpr (hIn n hn)
  have hInv (i : Fin 3) (hi : i ≠ 2) (n : WaveVector) (hn : p i n ≠ 0) : wIn n ≠ 0 := by
    intro hzero
    apply hn
    simp only [p, periodicSmoothConvectionMultipliers, hJ, if_neg hi, periodicDyadicInverseInputMultiplier]
    change wIn n / (frequencyMagnitude n : ℂ) = 0
    rw [hzero, zero_div]
  have hsInput (k : ℤ) (hk : ∃ n ∈ periodicDyadicBandModes k, wIn n ≠ 0) :
      0 < k ∧ periodicDyadicBandModes k ⊆ E :=
    periodicConvectionActiveShell_of_forall_labels wIn (fun j => 0 < j ∧ periodicDyadicBandModes j ⊆ E)
      (hInputBand wIn hInD) k hk
  have hsOutput (k : ℤ) (hk : ∃ n ∈ periodicDyadicBandModes k, wHigh n ≠ 0) :
      0 < k ∧ periodicDyadicBandModes k ⊆ E ∧
        P / 16 < periodicDyadicScale k ∧ periodicDyadicScale k < 32 * R :=
    periodicConvectionActiveShell_of_forall_labels wHigh
      (fun j => 0 < j ∧ periodicDyadicBandModes j ⊆ E ∧
        P / 16 < periodicDyadicScale j ∧ periodicDyadicScale j < 32 * R) hHighBand k hk
  refine ⟨Jinput, Jcover, E, hw, hOne, hSupport, hE₀, hDE, hSum,
    (periodicDyadicOutputMultiplier_split_collar Jcover P).1, ?_, ?_, ?_, ?_⟩
  · intro i n hn
    change periodicDyadicOutputMultiplier (J i) n = 0
    rw [hJ]
    by_cases hi : i = 2
    · simpa only [if_pos hi] using hHighPad n hn
    · simp only [if_neg hi]
      exact not_ne_iff.mp fun h => hn (hDE (hInD n h))
  · exact fun i hi n hn => hIn n (hInv i hi n hn)
  · intro i k hk
    by_cases hi : i = 2
    · subst i
      obtain ⟨hk₀, hkE, _, _⟩ := hsOutput k hk
      exact ⟨hk₀.le, hkE⟩
    · obtain ⟨n, hn, hp⟩ := hk
      obtain ⟨hk₀, hkE⟩ := hsInput k ⟨n, hn, hInv i hi n hp⟩
      exact ⟨hk₀.le, hkE⟩
  · intro k hk
    exact (hsOutput k hk).2.2

end NavierStokes
