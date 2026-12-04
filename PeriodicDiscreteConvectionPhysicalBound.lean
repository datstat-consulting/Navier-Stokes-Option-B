import PeriodicConvectionPhysicalThreeLeg
import PeriodicConvectionPhysicalEnvelope
import PeriodicDiscreteConvectionExpansion

open MeasureTheory

namespace NavierStokes

local notation "GridLabel" => PeriodicDiscretePhase periodicDyadicGridSize × Fin 3

/-- The finite polarized modes of one registry label, with its prescribed
    Fourier multiplier applied to the atom. -/
noncomputable def periodicWeightedConvectionModes (p : Fin 3 → WaveVector → ℂ)
    (j : Fin 3) (z : GridLabel) (n : WaveVector) : ComplexVelocity :=
  p j n • periodicDiscreteSolenoidalPacketModes z.1 (Pi.single z.2 (1 : ℂ)) n

/-- A weighted sampled kernel has the exact signed physical three-factor
    formula on the normalized torus. -/
theorem periodicDiscreteWeightedConvectionKernel_eq_integral
    (E : Finset WaveVector) (p : Fin 3 → WaveVector → ℂ) (z : Fin 3 → GridLabel)
    (hpad : ∀ n ∈ periodicDyadicBandModes (z 1).1.1, n ∉ E → p 1 n = 0) :
    periodicDiscreteWeightedConvectionKernel E p (z 0) (z 1) (z 2) =
      ∫ x : PacketTorus, (∑ j : Fin 3, ∑ i : Fin 3,
        periodicComplexVelocityModeSum E (periodicWeightedConvectionModes p 0 (z 0)) x j *
        periodicComplexVelocityModeSum E (periodicWeightedConvectionModes p 1 (z 1)) x i *
        periodicComplexReceiverDerivativeModeSum E (periodicWeightedConvectionModes p 2 (z 2)) x j i)
        ∂periodicTorusMeasure := by
  have hb (n : WaveVector) (hn : n ∉ E) : periodicWeightedConvectionModes p 1 (z 1) n = 0 := by
    by_cases hband : n ∈ periodicDyadicBandModes (z 1).1.1
    · rw [periodicWeightedConvectionModes, hpad n hband hn, zero_smul]
    · rw [periodicWeightedConvectionModes, periodicDiscreteSolenoidalPacketModes_eq_zero_of_notMem _ _ hband, smul_zero]
  symm
  exact integral_periodicComplexThreeLeg_eq_rawConvectionWork E E E
    (periodicWeightedConvectionModes p 0 (z 0)) (periodicWeightedConvectionModes p 1 (z 1))
    (periodicWeightedConvectionModes p 2 (z 2)) hb

set_option maxHeartbeats 3000000 in
/-- Pointwise decay of the weighted sampled polynomials controls their signed
    kernel with the full three-packet phase distance and the volume of any
    chosen shell, in particular the largest one. -/
theorem norm_periodicDiscreteWeightedConvectionKernel_le_of_envelopes (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (p : Fin 3 → WaveVector → ℂ)
      (z : Fin 3 → GridLabel) (a : Fin 3) (A : Fin 3 → ℝ), (∀ j, 0 ≤ A j) →
      (∀ n ∈ periodicDyadicBandModes (z 1).1.1, n ∉ E → p 1 n = 0) →
      let k (j : Fin 3) := (z j).1.1
      let q (j : Fin 3) := periodicConvectionGridPhase (z j).1
      (∀ j < (2 : Fin 3), ∀ (x : PacketTorus) (i : Fin 3),
        ‖periodicComplexVelocityModeSum E (periodicWeightedConvectionModes p j (z j)) x i‖ ≤
          A j / periodicConvectionEnvelope (k j) (q j) x ^ (m + 8)) →
      (∀ (x : PacketTorus) (j i : Fin 3),
        ‖periodicComplexReceiverDerivativeModeSum E (periodicWeightedConvectionModes p 2 (z 2)) x j i‖ ≤
          A 2 / periodicConvectionEnvelope (k 2) (q 2) x ^ (m + 8)) →
      ‖periodicDiscreteWeightedConvectionKernel E p (z 0) (z 1) (z 2)‖ ≤
        (C * (A 0 * A 1 * A 2) * (1 / periodicDyadicScale (k a)) ^ 3) /
          (1 + periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (q 0) (q 1) (q 2)) ^ m := by
  obtain ⟨B, hB, hEnvelope⟩ := norm_integral_three_periodicConvectionEnvelopes_le m
  refine ⟨9 * (2 : ℝ) ^ m * B, mul_nonneg (by positivity) hB, ?_⟩
  intro E p z a A hA hpad k q hInput hOutput
  let F (j i : Fin 3) : Fin 3 → PacketTorus → ℂ := ![
    fun x => periodicComplexVelocityModeSum E (periodicWeightedConvectionModes p 0 (z 0)) x j,
    fun x => periodicComplexVelocityModeSum E (periodicWeightedConvectionModes p 1 (z 1)) x i,
    fun x => periodicComplexReceiverDerivativeModeSum E (periodicWeightedConvectionModes p 2 (z 2)) x j i]
  let D := periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (q 0) (q 1) (q 2)
  let c := ((2 : ℝ) ^ m * (A 0 * A 1 * A 2) * (B * (1 / periodicDyadicScale (k a)) ^ 3)) / (1 + D) ^ m
  have hCont (j i r : Fin 3) : Continuous (F j i r) := by
    fin_cases r
    · exact continuous_periodicComplexVelocityModeSum _ _ _
    · exact continuous_periodicComplexVelocityModeSum _ _ _
    · exact continuous_periodicComplexReceiverDerivativeModeSum _ _ _ _
  have hCap (j i r : Fin 3) (x : PacketTorus) :
      ‖F j i r x‖ ≤ A r / periodicConvectionEnvelope (k r) (q r) x ^ (m + 8) := by
    fin_cases r
    · exact hInput 0 (by decide) x j
    · exact hInput 1 (by decide) x i
    · exact hOutput x j i
  let f (j i : Fin 3) (x : PacketTorus) := F j i 0 x * F j i 1 x * F j i 2 x
  have hInt (j i : Fin 3) : Integrable (f j i) periodicTorusMeasure :=
    (((hCont j i 0).mul (hCont j i 1)).mul (hCont j i 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [periodicDiscreteWeightedConvectionKernel_eq_integral E p z hpad]
  change ‖∫ x, (∑ j : Fin 3, ∑ i : Fin 3, f j i x) ∂periodicTorusMeasure‖ ≤ _
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun i _ => hInt j i)]
  have hSplit (j : Fin 3) : (∫ x, (∑ i : Fin 3, f j i x) ∂periodicTorusMeasure) =
      ∑ i : Fin 3, ∫ x, f j i x ∂periodicTorusMeasure :=
    integral_finset_sum _ (fun i _ => hInt j i)
  simp_rw [hSplit]
  calc
    _ ≤ ∑ j : Fin 3, ∑ i : Fin 3, ‖∫ x, f j i x ∂periodicTorusMeasure‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _j : Fin 3, ∑ _i : Fin 3, c :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        hEnvelope k q a A hA (F j i) (hCont j i) (hCap j i)
    _ = _ := by simp [c, D]; ring

end NavierStokes
