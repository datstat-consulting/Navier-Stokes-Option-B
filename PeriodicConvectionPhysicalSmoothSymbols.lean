import PeriodicAffineDyadicOutputGate
import PeriodicConvectionPhysicalPacketKernel

open scoped ComplexConjugate

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

theorem periodicDyadicOutputMultiplier_eq_receiverSquareGate (J : Finset ℤ) (n : WaveVector) :
    periodicDyadicOutputMultiplier J n = periodicDyadicReceiverSquareGate J n := by
  simp only [periodicDyadicOutputMultiplier, periodicDyadicReceiverSquareGate, Complex.ofReal_sum, Complex.ofReal_pow]

private theorem conj_periodicDyadicOutputMultiplier (J : Finset ℤ) (n : WaveVector) :
    conj (periodicDyadicOutputMultiplier J n) = periodicDyadicOutputMultiplier J n := by
  simp only [periodicDyadicOutputMultiplier, Complex.conj_ofReal]

private theorem periodicAffineReceiverFourierKernel_const_mul_gate (k : ℤ) (S : Finset WaveVector)
    (symbol : WaveVector → ℂ) (a : ℂ) (q : WaveVector) (i j : Fin 3) (x : PacketTorus) :
    periodicAffineReceiverFourierKernel k S (fun n => a * symbol n) q i j x =
      a * periodicAffineReceiverFourierKernel k S symbol q i j x := by
  unfold periodicAffineReceiverFourierKernel
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by simp only [periodicAffineReceiverKernelAmplitude]; ring

/-- Multiplication by a normalized real annular weight keeps the gate's
    shell-scale difference control uniform over the selected shell list. -/
theorem exists_periodicDyadicOutputMultiplier_weighted_shell_difference_bounds
    {ι : Type*} (weight : ι → ℤ → WaveVector → ℝ)
    (hweight : ∀ r : ℕ, ∃ D ≥ (0 : ℝ), ∀ (a : ι) (k : ℤ) (l : Fin 3) (n : WaveVector),
      ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] (weight a k)) n‖ ≤ D / periodicDyadicScale k ^ r)
    (m : ℕ) :
    ∃ G ≥ (0 : ℝ), ∀ (a : ι) (k : ℤ) (J : Finset ℤ), ∃ symbol : WaveVector → ℂ,
      (∀ n ∈ periodicDyadicBandModes k, symbol n = (weight a k n : ℂ) * periodicDyadicOutputMultiplier J n) ∧
      (∀ r ≤ m, ∀ (l : Fin 3) (n : WaveVector),
        ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] symbol) n‖ ≤ G / periodicDyadicScale k ^ r) := by
  classical
  obtain ⟨B, hB, hGate⟩ := exists_periodicDyadicReceiverSquareGate_shell_difference_bounds m
  choose D hD hWeight using hweight
  let M := ∑ r ∈ Finset.range (m + 1), D r
  have hM : 0 ≤ M := Finset.sum_nonneg fun r _ => hD r
  have hDM {r : ℕ} (hr : r ≤ m) : D r ≤ M :=
    Finset.single_le_sum (fun t _ => hD t) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  refine ⟨(2 : ℝ) ^ m * M * B, by positivity, ?_⟩
  intro a k J
  obtain ⟨g, hg, hgDiff⟩ := hGate k J
  let p (n : WaveVector) : ℂ := weight a k n
  let R := periodicDyadicScale k
  have hR : 0 < R := periodicDyadicScale_pos _
  refine ⟨p * g, fun n hn => by rw [Pi.mul_apply, hg n hn, periodicDyadicOutputMultiplier_eq_receiverSquareGate], ?_⟩
  intro r hr l n
  let d : WaveVector := Pi.single l 1
  have hp (s : ℕ) (hs : s ≤ r) (q : WaveVector) : ‖((fwdDiff d)^[s] p) q‖ ≤ M * R⁻¹ ^ s := by
    rw [show ((fwdDiff d)^[s] p) q = (↑(((fwdDiff d)^[s] (weight a k)) q) : ℂ) from
      map_iterate_fwdDiff Complex.ofRealHom.toAddMonoidHom d (weight a k) s q, Complex.norm_real]
    have h := (hWeight s a k l q).trans (div_le_div_of_nonneg_right (hDM (hs.trans hr)) (pow_nonneg hR.le _))
    simpa only [div_eq_mul_inv, inv_pow] using h
  have hlocal (s : ℕ) (hs : s ≤ r) (q : WaveVector) : ‖((fwdDiff d)^[s] g) q‖ ≤ B * R⁻¹ ^ s := by
    simpa only [div_eq_mul_inv, inv_pow] using hgDiff s (hs.trans hr) l q
  calc
    _ ≤ (2 : ℝ) ^ r * M * B * R⁻¹ ^ r := norm_iterate_fwdDiff_mul_le d (inv_nonneg.mpr hR.le) hM hB hp hlocal n
    _ ≤ (2 : ℝ) ^ m * M * B * R⁻¹ ^ r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) hM) hB)
        (pow_nonneg (inv_nonneg.mpr hR.le) _)
    _ = _ := by rw [inv_pow, ← div_eq_mul_inv]

/-- The actual input multiplier applies the smooth retained gate to the
    inverse-gradient ownership atom. -/
noncomputable def periodicDyadicInverseInputMultiplier (J : Finset ℤ) (n : WaveVector) : ℂ :=
  periodicDyadicOutputMultiplier J n / (frequencyMagnitude n : ℂ)

theorem exists_periodicDyadicInverseInputMultiplier_shell_difference_bounds (m : ℕ) :
    ∃ G ≥ (0 : ℝ), ∀ (k : ℤ) (J : Finset ℤ), ∃ symbol : WaveVector → ℂ,
      (∀ n ∈ periodicDyadicBandModes k,
        symbol n = (periodicAnnularInverseMagnitudeSymbol k n : ℂ) * periodicDyadicOutputMultiplier J n) ∧
      (∀ r ≤ m, ∀ (l : Fin 3) (n : WaveVector),
        ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] symbol) n‖ ≤ G / periodicDyadicScale k ^ r) := by
  have h (r : ℕ) := norm_periodicAnnularInverseMagnitudeSymbol_iterate_axis_fwdDiff_le r
  apply (exists_periodicDyadicOutputMultiplier_weighted_shell_difference_bounds
    (fun (_ : Unit) => periodicAnnularInverseMagnitudeSymbol) (fun r => by
      obtain ⟨C, hC, h⟩ := h r
      exact ⟨C, hC, fun _ k l n => h l k n⟩) m).imp ?_
  intro G hG
  exact ⟨hG.1, hG.2 ()⟩

/-- The normalized output derivative and the actual smooth high gate have
    one difference constant on every analysis shell. -/
theorem exists_periodicDyadicDerivativeOutputMultiplier_shell_difference_bounds (m : ℕ) :
    ∃ G ≥ (0 : ℝ), ∀ (l : Fin 3) (k : ℤ) (J : Finset ℤ), ∃ symbol : WaveVector → ℂ,
      (∀ n ∈ periodicDyadicBandModes k,
        symbol n = (periodicAnnularNormalizedDerivativeSymbol l k n : ℂ) * periodicDyadicOutputMultiplier J n) ∧
      (∀ r ≤ m, ∀ (d : Fin 3) (n : WaveVector),
        ‖((fwdDiff (Pi.single d (1 : ℤ)))^[r] symbol) n‖ ≤ G / periodicDyadicScale k ^ r) :=
  exists_periodicDyadicOutputMultiplier_weighted_shell_difference_bounds periodicAnnularNormalizedDerivativeSymbol
    (fun r => by
      obtain ⟨C, hC, h⟩ := norm_periodicAnnularNormalizedDerivativeSymbol_iterate_axis_fwdDiff_le r
      exact ⟨C, hC, fun l k d n => h l d k n⟩) m

/-- Either inverse-gradient input polynomial inherits joint packet decay.
    The explicit inverse shell scale comes from the physical registry atom. -/
theorem norm_periodicComplexVelocityModeSum_discreteInverseInput_le_phase (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset WaveVector) (J : Finset ℤ) (z : GridPhase) (x : PacketTorus),
      0 ≤ z.1 → (∀ n ∈ periodicDyadicBandModes z.1, n ∉ S → periodicDyadicOutputMultiplier J n = 0) →
      ∀ i j : Fin 3,
        let R := periodicDyadicScale z.1
        ‖periodicComplexVelocityModeSum S (fun n => periodicDyadicInverseInputMultiplier J n •
          periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) x i‖ ≤
          periodicConvectionGridAmplitude z.1 * (C * Real.sqrt R /
            (1 + (R * ‖periodicPacketGridPoint z.2.1 - x‖ + frequencyMagnitude z.2.2 / R)) ^ m) := by
  obtain ⟨A, hA, hDecay⟩ := norm_periodicAffineReceiverFourierKernel_le_phase_of_gate_differences m
  obtain ⟨G, hG, hSymbol⟩ := exists_periodicDyadicInverseInputMultiplier_shell_difference_bounds m
  refine ⟨A * G, mul_nonneg hA hG, ?_⟩
  intro S J z x hz hpad i j R
  obtain ⟨symbol, hsym, hDiff⟩ := hSymbol z.1 J
  have hR : 0 < R := periodicDyadicScale_pos _
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hzero (n : WaveVector) (hn : n ∈ periodicDyadicBandModes z.1) (hns : n ∉ S) : symbol n = 0 := by
    rw [hsym n hn, hpad n hn hns, mul_zero]
  have hmatch (n : WaveVector) (hn : n ∈ periodicDyadicBandModes z.1) :
      conj (periodicDyadicInverseInputMultiplier J n) = ((R⁻¹ : ℝ) : ℂ) * symbol n := by
    have hf := (periodicDyadicScale_pos z.1).trans (mem_periodicDyadicBandModes.mp hn).1
    have hfC : (frequencyMagnitude n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf.ne'
    rw [periodicDyadicInverseInputMultiplier, map_div₀, Complex.conj_ofReal, conj_periodicDyadicOutputMultiplier,
      hsym n hn, periodicAnnularInverseMagnitudeSymbol_eq_of_mem hn]
    change _ = (↑(R⁻¹) : ℂ) * ((↑(R / frequencyMagnitude n) : ℂ) * periodicDyadicOutputMultiplier J n)
    push_cast
    field_simp [hRC, hfC]
  rw [← Complex.norm_conj, conj_periodicComplexVelocityModeSum_discreteSolenoidal_eq_kernel,
    periodicAffineReceiverFourierKernel_congr_gate_on_band z.1 S hmatch,
    periodicAffineReceiverFourierKernel_const_mul_gate, norm_mul, norm_mul, Complex.norm_real (periodicConvectionGridAmplitude _),
    Real.norm_eq_abs, abs_of_nonneg (periodicConvectionGridAmplitude_nonneg _), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le)]
  apply mul_le_mul_of_nonneg_left _ (periodicConvectionGridAmplitude_nonneg _)
  have h := hDecay hz S symbol hG hzero hDiff z.2.2 i j (periodicPacketGridPoint z.2.1 - x)
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)).trans_eq ?_
  rw [← mul_div_assoc]
  congr 1
  calc
    _ = (R⁻¹ * R) * ((A * G) * Real.sqrt R) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hR.ne', one_mul]

/-- The differentiated high output polynomial inherits joint packet decay
    with its one explicit derivative factor at the output shell scale. -/
theorem norm_periodicComplexReceiverDerivativeModeSum_discreteDyadicOutput_le_phase (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset WaveVector) (J : Finset ℤ) (z : GridPhase) (x : PacketTorus),
      0 ≤ z.1 → (∀ n ∈ periodicDyadicBandModes z.1, n ∉ S → periodicDyadicOutputMultiplier J n = 0) →
      ∀ l i j : Fin 3,
        let R := periodicDyadicScale z.1
        ‖periodicComplexReceiverDerivativeModeSum S (fun n => periodicDyadicOutputMultiplier J n •
          periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n) x l i‖ ≤
          periodicConvectionGridAmplitude z.1 * (C * (R * (R * Real.sqrt R)) /
            (1 + (R * ‖periodicPacketGridPoint z.2.1 - x‖ + frequencyMagnitude z.2.2 / R)) ^ m) := by
  obtain ⟨A, hA, hDecay⟩ := norm_periodicAffineReceiverFourierKernel_le_phase_of_gate_differences m
  obtain ⟨G, hG, hSymbol⟩ := exists_periodicDyadicDerivativeOutputMultiplier_shell_difference_bounds m
  refine ⟨‖frequencyUnit‖ * (A * G), by positivity, ?_⟩
  intro S J z x hz hpad l i j R
  obtain ⟨symbol, hsym, hDiff⟩ := hSymbol l z.1 J
  have hR : 0 < R := periodicDyadicScale_pos _
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hzero (n : WaveVector) (hn : n ∈ periodicDyadicBandModes z.1) (hns : n ∉ S) : symbol n = 0 := by
    rw [hsym n hn, hpad n hn hns, mul_zero]
  have hmatch (n : WaveVector) (hn : n ∈ periodicDyadicBandModes z.1) :
      (frequencyUnit * (n l : ℂ)) * conj (periodicDyadicOutputMultiplier J n) = (frequencyUnit * (R : ℂ)) * symbol n := by
    rw [conj_periodicDyadicOutputMultiplier, hsym n hn, periodicAnnularNormalizedDerivativeSymbol_eq_of_mem l hn]
    change _ = (frequencyUnit * (R : ℂ)) * ((↑((n l : ℝ) / R) : ℂ) * periodicDyadicOutputMultiplier J n)
    push_cast
    field_simp [hRC]
  rw [periodicComplexReceiverDerivativeModeSum_discreteSolenoidal_eq_kernel,
    periodicAffineReceiverFourierKernel_congr_gate_on_band z.1 S hmatch,
    periodicAffineReceiverFourierKernel_const_mul_gate, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (periodicConvectionGridAmplitude_nonneg _),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  apply mul_le_mul_of_nonneg_left _ (periodicConvectionGridAmplitude_nonneg _)
  have h := hDecay hz S symbol hG hzero hDiff z.2.2 i j (periodicPacketGridPoint z.2.1 - x)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖frequencyUnit‖ * R)).trans_eq (by ring)

end NavierStokes
