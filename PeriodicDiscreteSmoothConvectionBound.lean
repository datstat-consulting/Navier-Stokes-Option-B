import PeriodicConvectionPhysicalSmoothSymbols
import PeriodicDiscreteConvectionPhysicalBound

namespace NavierStokes

local notation "GridLabel" => PeriodicDiscretePhase periodicDyadicGridSize × Fin 3

/-- The two velocity factors use inverse-gradient registry atoms and the
    receiver uses the high output gate. -/
noncomputable def periodicSmoothConvectionMultipliers (J : Fin 3 → Finset ℤ)
    (i : Fin 3) : WaveVector → ℂ :=
  if i = 2 then periodicDyadicOutputMultiplier (J i) else periodicDyadicInverseInputMultiplier (J i)

/-- The physical shell factor for two inverse-gradient inputs and one
    differentiated receiver. The denominator is the largest shell volume. -/
noncomputable def periodicSmoothConvectionSliceWeight (k : Fin 3 → ℤ) : ℝ :=
  let R i := periodicDyadicScale (k i)
  (Real.sqrt (R 0) * Real.sqrt (R 1) * (R 2 * (R 2 * Real.sqrt (R 2)))) /
    (max (R 0) (max (R 1) (R 2))) ^ 3

theorem periodicSmoothConvectionSliceWeight_nonneg (k : Fin 3 → ℤ) :
    0 ≤ periodicSmoothConvectionSliceWeight k := by
  have h₀ := periodicDyadicScale_pos (k 0)
  have h₂ := periodicDyadicScale_pos (k 2)
  unfold periodicSmoothConvectionSliceWeight
  exact div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg h₂.le (mul_nonneg h₂.le (Real.sqrt_nonneg _))))
    (pow_nonneg (h₀.le.trans (le_max_left _ _)) _)

/-- The physical shell factor is bounded by the square root of the output
    scale. The two inverse input derivatives provide this gain. -/
theorem periodicSmoothConvectionSliceWeight_le_sqrt_output (k : Fin 3 → ℤ) :
    periodicSmoothConvectionSliceWeight k ≤ Real.sqrt (periodicDyadicScale (k 2)) := by
  let R (i : Fin 3) := periodicDyadicScale (k i)
  let M := max (R 0) (max (R 1) (R 2))
  have hR (i : Fin 3) : 0 < R i := periodicDyadicScale_pos _
  have h₀ : R 0 ≤ M := le_max_left _ _
  have h₁ : R 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : R 2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0 < M := (hR 0).trans_le h₀
  have hin : Real.sqrt (R 0) * Real.sqrt (R 1) ≤ M :=
    (mul_le_mul (Real.sqrt_le_sqrt h₀) (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hM.le)
  have hout : R 2 * (R 2 * Real.sqrt (R 2)) ≤ M ^ 2 * Real.sqrt (R 2) := by
    rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hR 2).le h₂ 2) (Real.sqrt_nonneg _)
  change (Real.sqrt (R 0) * Real.sqrt (R 1) * (R 2 * (R 2 * Real.sqrt (R 2)))) / M ^ 3 ≤
    Real.sqrt (R 2)
  apply (div_le_iff₀ (pow_pos hM _)).mpr
  exact (mul_le_mul hin hout (mul_nonneg (hR 2).le (mul_nonneg (hR 2).le (Real.sqrt_nonneg _))) hM.le).trans_eq
    (by ring)

set_option maxHeartbeats 4800000 in
/-- The actual three smooth gates give a uniform sampled kernel bound.
    The two inverse input scales and the derivative on the receiver are
    present in the shell factor. The three analysis coefficients are left
    available for a localized power estimate. -/
theorem norm_periodicDiscreteWeightedConvectionKernel_smoothGates_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (J : Fin 3 → Finset ℤ) (z : Fin 3 → GridLabel),
      let k (i : Fin 3) := (z i).1.1
      let q (i : Fin 3) := periodicConvectionGridPhase (z i).1
      (∀ i, 0 ≤ k i) →
      (∀ i n, n ∈ periodicDyadicBandModes (k i) → n ∉ E → periodicDyadicOutputMultiplier (J i) n = 0) →
      ‖periodicDiscreteWeightedConvectionKernel E (periodicSmoothConvectionMultipliers J) (z 0) (z 1) (z 2)‖ ≤
        ((periodicConvectionGridAmplitude (k 0) * periodicConvectionGridAmplitude (k 1) *
          periodicConvectionGridAmplitude (k 2)) * (C * periodicSmoothConvectionSliceWeight k)) /
            (1 + periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (q 0) (q 1) (q 2)) ^ m := by
  obtain ⟨B, hB, hCore⟩ := norm_periodicDiscreteWeightedConvectionKernel_le_of_envelopes m
  obtain ⟨I, hI, hInput⟩ := norm_periodicComplexVelocityModeSum_discreteInverseInput_le_phase (m + 8)
  obtain ⟨O, hO, hOutput⟩ := norm_periodicComplexReceiverDerivativeModeSum_discreteDyadicOutput_le_phase (m + 8)
  refine ⟨B * I * I * O, by positivity, ?_⟩
  intro E J z k q hk hpad
  let R (i : Fin 3) := periodicDyadicScale (k i)
  let d (i : Fin 3) := periodicConvectionGridAmplitude (k i)
  let p := periodicSmoothConvectionMultipliers J
  let A (i : Fin 3) := if i = 2 then d i * (O * (R i * (R i * Real.sqrt (R i))))
    else d i * (I * Real.sqrt (R i))
  have hA (i : Fin 3) : 0 ≤ A i := by
    by_cases hi : i = 2
    · simp only [A, if_pos hi]
      exact mul_nonneg (periodicConvectionGridAmplitude_nonneg _) (mul_nonneg hO
        (mul_nonneg (periodicDyadicScale_pos _).le (mul_nonneg (periodicDyadicScale_pos _).le (Real.sqrt_nonneg _))))
    · simp only [A, if_neg hi]
      exact mul_nonneg (periodicConvectionGridAmplitude_nonneg _) (mul_nonneg hI (Real.sqrt_nonneg _))
  have hP (n : WaveVector) (hn : n ∈ periodicDyadicBandModes (k 1)) (he : n ∉ E) : p 1 n = 0 := by
    simp [p, periodicSmoothConvectionMultipliers, periodicDyadicInverseInputMultiplier, hpad 1 n hn he]
  have hIn (i : Fin 3) (hi : i < 2) (x : PacketTorus) (j : Fin 3) :
      ‖periodicComplexVelocityModeSum E (periodicWeightedConvectionModes p i (z i)) x j‖ ≤
        A i / periodicConvectionEnvelope (k i) (q i) x ^ (m + 8) := by
    have hn : i ≠ 2 := ne_of_lt hi
    have h := hInput E (J i) (z i).1 x (hk i) (fun n => hpad i n) j (z i).2
    change ‖periodicComplexVelocityModeSum E (fun n => p i n •
      periodicDiscreteSolenoidalPacketModes (z i).1 (Pi.single (z i).2 (1 : ℂ)) n) x j‖ ≤ _
    simpa only [p, periodicSmoothConvectionMultipliers, if_neg hn,
      A, d, R, k, q, periodicConvectionGridPhase, periodicConvectionEnvelope, add_assoc, mul_div_assoc,
      norm_sub_rev (periodicPacketGridPoint (z i).1.2.1) x] using h
  have hOut (x : PacketTorus) (j i : Fin 3) :
      ‖periodicComplexReceiverDerivativeModeSum E (periodicWeightedConvectionModes p 2 (z 2)) x j i‖ ≤
        A 2 / periodicConvectionEnvelope (k 2) (q 2) x ^ (m + 8) := by
    have h := hOutput E (J 2) (z 2).1 x (hk 2) (fun n => hpad 2 n) j i (z 2).2
    simpa only [periodicWeightedConvectionModes, p, periodicSmoothConvectionMultipliers, if_pos rfl,
      A, d, R, k, q, periodicConvectionGridPhase, periodicConvectionEnvelope, add_assoc, mul_div_assoc,
      norm_sub_rev (periodicPacketGridPoint (z 2).1.2.1) x] using h
  obtain ⟨a, ha⟩ : ∃ a : Fin 3, R a = max (R 0) (max (R 1) (R 2)) := by
    rcases le_total (max (R 1) (R 2)) (R 0) with h | h
    · exact ⟨0, (max_eq_left h).symm⟩
    rcases le_total (R 2) (R 1) with h₂ | h₁
    · exact ⟨1, by rw [max_eq_right h, max_eq_left h₂]⟩
    · exact ⟨2, by rw [max_eq_right h, max_eq_right h₁]⟩
  refine (hCore E p z a A hA hP hIn hOut).trans_eq ?_
  congr 1
  change B * (A 0 * A 1 * A 2) * (1 / R a) ^ 3 =
    d 0 * d 1 * d 2 * ((B * I * I * O) * periodicSmoothConvectionSliceWeight k)
  rw [ha]
  simp only [A, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    if_false, if_pos rfl, periodicSmoothConvectionSliceWeight, R, div_eq_mul_inv]
  ring

end NavierStokes
