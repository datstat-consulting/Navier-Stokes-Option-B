import PeriodicConvectionPhysicalModes
import PeriodicAffineSampledReceiverPhaseDecay

open scoped ComplexConjugate

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private theorem periodicCharacter_origin (n : WaveVector) : UnitAddTorus.mFourier n (0 : PacketTorus) = 1 := by
  have h : torusPoint (0 : Space) = (0 : PacketTorus) := by funext i; simp [torusPoint]
  rw [← h, ← show modeCharacter n (0 : Space) = UnitAddTorus.mFourier n (torusPoint 0) from
    modeCharacter_eq_mFourier n 0]
  simp [modeCharacter]

/-- A smooth symbol can replace the Fourier gate wherever they agree on the
    analysis shell, since all coefficients in the finite kernel lie there. -/
theorem periodicAffineReceiverFourierKernel_congr_gate_on_band (k : ℤ) (S : Finset WaveVector)
    {gate symbol : WaveVector → ℂ} (hgate : ∀ n ∈ periodicDyadicBandModes k, gate n = symbol n)
    (q : WaveVector) (i j : Fin 3) (x : PacketTorus) :
    periodicAffineReceiverFourierKernel k S gate q i j x = periodicAffineReceiverFourierKernel k S symbol q i j x := by
  unfold periodicAffineReceiverFourierKernel
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [periodicAffineReceiverKernelAmplitude, hgate n (Finset.mem_inter.mp hn).1]

/-- The exact physical Fourier polynomial of a weighted sampled packet is
    the conjugate Gaussian/Leray kernel centered at the packet's grid point. -/
theorem conj_periodicComplexVelocityModeSum_discreteSolenoidal_eq_kernel
    (S : Finset WaveVector) (gate : WaveVector → ℂ) (z : GridPhase) (x : PacketTorus) (i j : Fin 3) :
    conj (periodicComplexVelocityModeSum S (fun n => gate n •
      periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) x i) =
      (periodicConvectionGridAmplitude z.1 : ℂ) *
        periodicAffineReceiverFourierKernel z.1 S (fun n => conj (gate n)) z.2.2 i j
          (periodicPacketGridPoint z.2.1 - x) := by
  classical
  let D := periodicDyadicBandModes z.1 ∩ S
  let a (n : WaveVector) :=
    (gate n • periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) i * UnitAddTorus.mFourier n x
  have hSum : (∑ n ∈ D, a n) = ∑ n ∈ S, a n := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro n hS hD
    have hn : n ∉ periodicDyadicBandModes z.1 := fun h => hD (Finset.mem_inter.mpr ⟨h, hS⟩)
    simp only [a, periodicDiscreteSolenoidalPacketModes_eq, periodicSolenoidalPacketModes_eq,
      if_neg hn, smul_zero, Pi.zero_apply, zero_mul]
  change conj (∑ n ∈ S, a n) = _
  rw [← hSum, map_sum, periodicAffineReceiverFourierKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hD => ?_
  have hn := (Finset.mem_inter.mp hD).1
  simp only [a, periodicAffineReceiverKernelAmplitude_eq_conj_atom, periodicDiscreteSolenoidalPacketModes_eq,
    periodicSolenoidalPacketModes_eq, if_pos hn, periodicConvectionGridPhase, Pi.smul_apply, smul_eq_mul,
    periodicCharacter_origin, mul_one, periodicCharacter_sub, map_mul, Complex.conj_ofReal,
    ← UnitAddTorus.mFourier_neg, neg_neg]
  ring

/-- Transferring the physical derivative to the sampled output multiplies
    the same kernel's Fourier amplitude by the exact derivative symbol. -/
theorem periodicComplexReceiverDerivativeModeSum_discreteSolenoidal_eq_kernel
    (S : Finset WaveVector) (gate : WaveVector → ℂ) (z : GridPhase) (x : PacketTorus) (l i j : Fin 3) :
    periodicComplexReceiverDerivativeModeSum S (fun n => gate n •
      periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) x l i =
      (periodicConvectionGridAmplitude z.1 : ℂ) *
        periodicAffineReceiverFourierKernel z.1 S (fun n => (frequencyUnit * (n l : ℂ)) * conj (gate n)) z.2.2 i j
          (periodicPacketGridPoint z.2.1 - x) := by
  let g (n : WaveVector) := conj (frequencyUnit * (n l : ℂ)) * gate n
  have h : periodicComplexReceiverDerivativeModeSum S (fun n => gate n •
      periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) x l i =
      conj (periodicComplexVelocityModeSum S (fun n => g n •
        periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) x i) := by
    unfold periodicComplexReceiverDerivativeModeSum periodicComplexVelocityModeSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [g, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj, ← UnitAddTorus.mFourier_neg]
    ring
  rw [h, conj_periodicComplexVelocityModeSum_discreteSolenoidal_eq_kernel]
  simp only [g, map_mul, Complex.conj_conj]

/-- A weighted physical velocity polynomial inherits the absolute spatial
    decay of the smooth receiver kernel on its actual Fourier section. -/
theorem norm_periodicComplexVelocityModeSum_discreteSolenoidal_le_of_gate_differences (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset WaveVector) (gate : WaveVector → ℂ) (z : GridPhase) (x : PacketTorus),
      0 ≤ z.1 → ∀ {G : ℝ}, 0 ≤ G →
        (∀ n ∈ periodicDyadicBandModes z.1, n ∉ S → gate n = 0) →
        let R := periodicDyadicScale z.1
        (∀ r ≤ m, ∀ (l : Fin 3) (n : WaveVector),
          ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] gate) n‖ ≤ G / R ^ r) →
        ∀ i j : Fin 3,
          ‖periodicComplexVelocityModeSum S (fun n => gate n •
            periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) x i‖ ≤
            periodicConvectionGridAmplitude z.1 *
              (C * G * (R * Real.sqrt R) / (1 + R * ‖periodicPacketGridPoint z.2.1 - x‖) ^ m) := by
  obtain ⟨C, hC, hDecay⟩ := norm_periodicAffineReceiverFourierKernel_le_of_gate_differences m
  refine ⟨C, hC, ?_⟩
  intro S gate z x hz G hG hpad R hgate i j
  have hConj (r : ℕ) (hr : r ≤ m) (l : Fin 3) (n : WaveVector) :
      ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] (fun n => conj (gate n))) n‖ ≤ G / R ^ r := by
    change ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] ((starRingEnd ℂ).toAddMonoidHom ∘ gate)) n‖ ≤ _
    rw [map_iterate_fwdDiff]
    change ‖conj (((fwdDiff (Pi.single l (1 : ℤ)))^[r] gate) n)‖ ≤ _
    rw [Complex.norm_conj]
    exact hgate r hr l n
  rw [← Complex.norm_conj, conj_periodicComplexVelocityModeSum_discreteSolenoidal_eq_kernel,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (periodicConvectionGridAmplitude_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (periodicConvectionGridAmplitude_nonneg _)
  exact hDecay hz S (fun n => conj (gate n)) hG (fun n hn hns => by simp [hpad n hn hns])
    hConj z.2.2 i j (periodicPacketGridPoint z.2.1 - x)

/-- The actual smooth square gate transfers the joint spatial and modulation
    decay to the sampled physical velocity polynomial. -/
theorem norm_periodicComplexVelocityModeSum_discreteSolenoidal_squareGate_le_phase (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset WaveVector) (J : Finset ℤ) (z : GridPhase) (x : PacketTorus),
      0 ≤ z.1 → (∀ n ∈ periodicDyadicBandModes z.1, n ∉ S → periodicDyadicReceiverSquareGate J n = 0) →
      ∀ i j : Fin 3,
        let R := periodicDyadicScale z.1
        ‖periodicComplexVelocityModeSum S (fun n => periodicDyadicReceiverSquareGate J n •
          periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) x i‖ ≤
          periodicConvectionGridAmplitude z.1 * (C * (R * Real.sqrt R) /
            (1 + (R * ‖periodicPacketGridPoint z.2.1 - x‖ + frequencyMagnitude z.2.2 / R)) ^ m) := by
  obtain ⟨C, hC, hDecay⟩ := norm_periodicAffineReceiverFourierKernel_squareGate_le_phase m
  refine ⟨C, hC, ?_⟩
  intro S J z x hz hpad i j R
  have hgate : (fun n => conj (periodicDyadicReceiverSquareGate J n)) = periodicDyadicReceiverSquareGate J := by
    funext n
    simp only [periodicDyadicReceiverSquareGate, map_sum, map_pow, Complex.conj_ofReal]
  rw [← Complex.norm_conj, conj_periodicComplexVelocityModeSum_discreteSolenoidal_eq_kernel,
    hgate, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (periodicConvectionGridAmplitude_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hDecay hz S J hpad z.2.2 i j (periodicPacketGridPoint z.2.1 - x))
    (periodicConvectionGridAmplitude_nonneg _)

/-- The differentiated receiver polynomial inherits spatial decay from the
    lattice differences of its exact derivative-weighted symbol. -/
theorem norm_periodicComplexReceiverDerivativeModeSum_discreteSolenoidal_le_of_symbol_differences (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset WaveVector) (gate : WaveVector → ℂ) (z : GridPhase) (x : PacketTorus),
      0 ≤ z.1 → ∀ {G : ℝ}, 0 ≤ G →
        let R := periodicDyadicScale z.1
        ∀ (l : Fin 3) (symbol : WaveVector → ℂ),
          (∀ n ∈ periodicDyadicBandModes z.1, (frequencyUnit * (n l : ℂ)) * conj (gate n) = symbol n) →
          (∀ n ∈ periodicDyadicBandModes z.1, n ∉ S → symbol n = 0) →
          (∀ r ≤ m, ∀ (d : Fin 3) (n : WaveVector),
            ‖((fwdDiff (Pi.single d (1 : ℤ)))^[r] symbol) n‖ ≤ G / R ^ r) →
          ∀ i j : Fin 3,
            ‖periodicComplexReceiverDerivativeModeSum S (fun n => gate n •
              periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) x l i‖ ≤
              periodicConvectionGridAmplitude z.1 *
                (C * G * (R * Real.sqrt R) / (1 + R * ‖periodicPacketGridPoint z.2.1 - x‖) ^ m) := by
  obtain ⟨C, hC, hDecay⟩ := norm_periodicAffineReceiverFourierKernel_le_of_gate_differences m
  refine ⟨C, hC, ?_⟩
  intro S gate z x hz G hG R l symbol hmatch hpad hgate i j
  rw [periodicComplexReceiverDerivativeModeSum_discreteSolenoidal_eq_kernel,
    periodicAffineReceiverFourierKernel_congr_gate_on_band z.1 S hmatch,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (periodicConvectionGridAmplitude_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (periodicConvectionGridAmplitude_nonneg _)
  exact hDecay hz S symbol hG hpad hgate z.2.2 i j (periodicPacketGridPoint z.2.1 - x)

end NavierStokes
