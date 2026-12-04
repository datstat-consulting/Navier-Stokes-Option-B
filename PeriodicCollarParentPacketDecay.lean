import PeriodicCollarParentFourierSynthesis
import PeriodicDiscreteConvectionRows
import PeriodicAnnularInverse

open scoped ComplexConjugate ENNReal

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private theorem periodicAffineReceiverFourierKernel_scale_gate (k : ℤ) (S : Finset WaveVector)
    (symbol : WaveVector → ℂ) (a : ℂ) (q : WaveVector) (i j : Fin 3) (x : PacketTorus) :
    periodicAffineReceiverFourierKernel k S (fun n => a * symbol n) q i j x =
      a * periodicAffineReceiverFourierKernel k S symbol q i j x := by
  unfold periodicAffineReceiverFourierKernel
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by simp only [periodicAffineReceiverKernelAmplitude]; ring

/-- A sampled atom with the terminal detector's actual gradient weight
    has arbitrary joint spatial and modulation decay. Padding by its full
    analysis band keeps the smooth multiplier in the physical polynomial. -/
theorem norm_periodicComplexVelocityModeSum_discreteGradient_le_phase (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset WaveVector) (z : GridPhase) (x : PacketTorus),
      0 ≤ z.1 → periodicDyadicBandModes z.1 ⊆ S → ∀ i j : Fin 3,
        let R := periodicDyadicScale z.1
        ‖periodicComplexVelocityModeSum S (fun n => (frequencyMagnitude n : ℂ) •
          periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) x i‖ ≤
          periodicConvectionGridAmplitude z.1 *
            (C * (R * (R * Real.sqrt R)) /
              (1 + (R * ‖periodicPacketGridPoint z.2.1 - x‖ + frequencyMagnitude z.2.2 / R)) ^ m) := by
  classical
  obtain ⟨A, hA, hDecay⟩ := norm_periodicAffineReceiverFourierKernel_le_phase_of_gate_differences m
  choose B hB hBdiff using norm_periodicAnnularMagnitudeSymbol_iterate_axis_fwdDiff_le
  let G := ∑ r ∈ Finset.range (m + 1), B r
  have hG : 0 ≤ G := Finset.sum_nonneg fun r _ => hB r
  refine ⟨A * G, mul_nonneg hA hG, ?_⟩
  intro S z x hz hpad i j R
  let symbol (n : WaveVector) : ℂ := periodicAnnularMagnitudeSymbol z.1 n
  have hR : 0 < R := periodicDyadicScale_pos _
  have hDiff (r : ℕ) (hr : r ≤ m) (l : Fin 3) (n : WaveVector) :
      ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] symbol) n‖ ≤ G / R ^ r := by
    rw [show ((fwdDiff (Pi.single l (1 : ℤ)))^[r] symbol) n =
      (↑(((fwdDiff (Pi.single l (1 : ℤ)))^[r] (periodicAnnularMagnitudeSymbol z.1)) n) : ℂ) from
      map_iterate_fwdDiff Complex.ofRealHom.toAddMonoidHom (Pi.single l (1 : ℤ))
        (periodicAnnularMagnitudeSymbol z.1) r n, Complex.norm_real]
    exact (hBdiff r l z.1 n).trans (div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun d _ => hB d) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))) (pow_nonneg hR.le _))
  have hMatch (n : WaveVector) (hn : n ∈ periodicDyadicBandModes z.1) :
      conj (frequencyMagnitude n : ℂ) = (R : ℂ) * symbol n := by
    change _ = (R : ℂ) * (periodicAnnularMagnitudeSymbol z.1 n : ℂ)
    rw [Complex.conj_ofReal, periodicAnnularMagnitudeSymbol_eq_of_mem hn, Complex.ofReal_div]
    change _ = (R : ℂ) * ((frequencyMagnitude n : ℂ) / (R : ℂ))
    field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
  rw [← Complex.norm_conj, conj_periodicComplexVelocityModeSum_discreteSolenoidal_eq_kernel,
    periodicAffineReceiverFourierKernel_congr_gate_on_band z.1 S hMatch,
    periodicAffineReceiverFourierKernel_scale_gate, norm_mul, norm_mul, Complex.norm_real (periodicConvectionGridAmplitude _),
    Real.norm_eq_abs, abs_of_nonneg (periodicConvectionGridAmplitude_nonneg _), Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR]
  apply mul_le_mul_of_nonneg_left _ (periodicConvectionGridAmplitude_nonneg _)
  have h := hDecay hz S symbol hG (fun n hn hns => (hns (hpad hn)).elim) hDiff
    z.2.2 i j (periodicPacketGridPoint z.2.1 - x)
  exact (mul_le_mul_of_nonneg_left h hR.le).trans_eq (by ring)

#print axioms norm_periodicComplexVelocityModeSum_discreteGradient_le_phase

end NavierStokes
