import PeriodicAffineSampledReceiverDyadicGate

open Set
open scoped ComplexConjugate ENNReal

namespace NavierStokes

private theorem norm_periodicAnnularLeraySymbol_complex_le (i j : Fin 3) (k : ℤ) (n : WaveVector) :
    ‖(periodicAnnularLeraySymbol i j k n : ℂ)‖ ≤ 4 := by
  let e : ComplexVelocity := Pi.single j 1
  have he : ‖e‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro t
    by_cases ht : t = j <;> simp [e, ht]
  have hproj : (periodicAnnularLeraySymbol i j k n : ℂ) =
      (periodicDyadicBand k n : ℂ) * lerayMode n e i := by
    simpa [e, Pi.single_apply, mul_ite] using periodicAnnularLeraySymbol_apply i k n e
  rw [hproj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (abs_periodicDyadicBand_le_one k n)
    ((norm_le_pi_norm (lerayMode n e) i).trans ((norm_lerayMode_le n e).trans (by linarith)))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem one_add_modulation_le_of_mem_shell {k : ℤ} {n : WaveVector}
    (hn : n ∈ periodicDyadicBandModes k) (q : WaveVector) :
    1 + frequencyMagnitude q / periodicDyadicScale k ≤
      5 * (1 + frequencyMagnitude (n - q) / periodicDyadicScale k) := by
  let R := periodicDyadicScale k
  have hR : 0 < R := periodicDyadicScale_pos _
  have h := frequencyMagnitude_sub_le n (n - q)
  rw [show n - (n - q) = q by abel] at h
  have hn₄ : frequencyMagnitude n ≤ 4 * R := (mem_periodicDyadicBandModes.mp hn).2.le
  have hd : frequencyMagnitude q / R ≤ (4 * R + frequencyMagnitude (n - q)) / R :=
    div_le_div_of_nonneg_right (h.trans (add_le_add_left hn₄ _)) hR.le
  rw [add_div, mul_div_cancel_right₀ _ hR.ne'] at hd
  linarith only [hd, div_nonneg (frequencyMagnitude_nonneg (n - q)) hR.le]

/-- A sampled receiver kernel has arbitrary polynomial modulation decay.
    The finite section may be arbitrary for this frequency estimate. -/
theorem norm_periodicAffineReceiverFourierKernel_le_modulation (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (E : Finset WaveVector) (gate : WaveVector → ℂ) {G : ℝ},
      0 ≤ G → (∀ n ∈ periodicDyadicBandModes k, ‖gate n‖ ≤ G) →
      ∀ (q : WaveVector) (i j : Fin 3) (x : PacketTorus),
        let R := periodicDyadicScale k
        ‖periodicAffineReceiverFourierKernel k E gate q i j x‖ ≤
          C * G * (R * Real.sqrt R) / (1 + frequencyMagnitude q / R) ^ m := by
  let V := (8 / (2 * Real.pi) + 3) ^ 3
  let D := (5 : ℝ) ^ m * periodicGaussianDecayConstant m
  have hD : 0 ≤ D := by dsimp only [D]; positivity [periodicGaussianDecayConstant_pos m]
  refine ⟨V * (4 * D), by dsimp only [V]; positivity, ?_⟩
  intro k hk E gate G hG hg q i j x R
  let P := periodicDyadicBandModes k ∩ E
  let Q := (1 + frequencyMagnitude q / R) ^ m
  have hR : 0 < R := periodicDyadicScale_pos k
  have hR₁ : 1 ≤ R := by simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hk
  have hQ : 0 < Q := by dsimp only [Q]; positivity [frequencyMagnitude_nonneg q]
  have hGaussian (n : WaveVector) (hn : n ∈ periodicDyadicBandModes k) :
      ‖UnitAddTorus.mFourierCoeff (periodicGaussianWindow R) (n - q)‖ ≤ (D / (R * Real.sqrt R)) / Q := by
    refine (norm_mFourierCoeff_periodicGaussianWindow_le hR m (n - q)).trans ?_
    apply (div_le_div_iff₀ (pow_pos (by positivity [frequencyMagnitude_nonneg (n - q)]) _) hQ).2
    have hp : Q ≤ (5 : ℝ) ^ m * (1 + frequencyMagnitude (n - q) / R) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity [frequencyMagnitude_nonneg q])
        (one_add_modulation_le_of_mem_shell hn q) _
    calc
      _ ≤ (periodicGaussianDecayConstant m / (R * Real.sqrt R)) *
          ((5 : ℝ) ^ m * (1 + frequencyMagnitude (n - q) / R) ^ m) :=
        mul_le_mul_of_nonneg_left hp (by positivity [periodicGaussianDecayConstant_pos m])
      _ = _ := by dsimp only [D]; ring
  have hcard : (P.card : ℝ) ≤ V * R ^ 3 :=
    (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_left : P ⊆ periodicDyadicBandModes k) :
      (P.card : ℝ) ≤ ((periodicDyadicBandModes k).card : ℝ)).trans (card_periodicDyadicBandModes_le hR₁)
  have hScale : R ^ 3 / (R * Real.sqrt R) = R * Real.sqrt R := by
    apply (div_eq_iff (mul_ne_zero hR.ne' (Real.sqrt_pos.2 hR).ne')).2
    have hs : Real.sqrt R * Real.sqrt R = R := by simpa only [pow_two] using Real.sq_sqrt hR.le
    rw [mul_mul_mul_comm, hs]
    ring
  unfold periodicAffineReceiverFourierKernel
  calc
    _ ≤ ∑ _n ∈ P, G * 4 * ((D / (R * Real.sqrt R)) / Q) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hs := (Finset.mem_inter.mp hn).1
      simp only [periodicAffineReceiverKernelAmplitude, norm_mul, Complex.norm_conj, norm_periodicCharacter, mul_one]
      exact mul_le_mul (mul_le_mul (hg n hs) (norm_periodicAnnularLeraySymbol_complex_le i j k n)
        (norm_nonneg _) hG) (hGaussian n hs) (norm_nonneg _) (by positivity)
    _ = (P.card : ℝ) * (G * 4 * ((D / (R * Real.sqrt R)) / Q)) := by simp [nsmul_eq_mul]
    _ ≤ (V * R ^ 3) * (G * 4 * ((D / (R * Real.sqrt R)) / Q)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      calc
        _ = V * (4 * D) * G * (R ^ 3 / (R * Real.sqrt R)) / Q := by ring
        _ = _ := by rw [hScale]

theorem norm_periodicDyadicReceiverSquareGate_le_one (J : Finset ℤ) (n : WaveVector) :
    ‖periodicDyadicReceiverSquareGate J n‖ ≤ 1 := by
  by_cases h : n = 0
  · subst n
    simp [periodicDyadicReceiverSquareGate, periodicDyadicBand_eq_zero_of_notMem,
      periodicDyadicBandModes_zero_notMem]
  · have hsum : (∑ j ∈ J, periodicDyadicBand j n ^ 2) ≤ 1 := by
      apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _), ENNReal.ofReal_one]
      simp_rw [← periodicBandWeight_periodicDyadicBand_eq]
      exact (ENNReal.sum_le_tsum J).trans_eq (tsum_periodicDyadicBandWeight_eq_one h)
    refine (norm_sum_le _ _).trans ?_
    simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hsum

private theorem le_mixed_radial_of_le (m : ℕ) {a b T C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hA : T ≤ C / (1 + a) ^ m) (hB : T ≤ C / (1 + b) ^ m) :
    T ≤ (2 : ℝ) ^ m * C / (1 + (a + b)) ^ m := by
  have hbound {d : ℝ} (hd : 0 ≤ d) (hSum : 1 + (a + b) ≤ 2 * (1 + d))
      (hT : T ≤ C / (1 + d) ^ m) : T ≤ (2 : ℝ) ^ m * C / (1 + (a + b)) ^ m := by
    refine hT.trans ((div_le_div_iff₀ (pow_pos (by positivity) _) (pow_pos (by positivity) _)).2 ?_)
    have hp : (1 + (a + b)) ^ m ≤ (2 : ℝ) ^ m * (1 + d) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hSum _
    exact (mul_le_mul_of_nonneg_left hp hC).trans_eq (by ring)
  rcases le_total a b with h | h
  · exact hbound hb (by linarith) hB
  · exact hbound ha (by linarith) hA

/-- A gate with uniform shell-scale differences gives joint spatial and
    modulation decay for the exact finite receiver kernel. -/
theorem norm_periodicAffineReceiverFourierKernel_le_phase_of_gate_differences (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (E : Finset WaveVector) (gate : WaveVector → ℂ) {G : ℝ}, 0 ≤ G →
      (∀ n ∈ periodicDyadicBandModes k, n ∉ E → gate n = 0) →
      let R := periodicDyadicScale k
      (∀ r ≤ m, ∀ (l : Fin 3) (n : WaveVector),
        ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] gate) n‖ ≤ G / R ^ r) →
      ∀ (q : WaveVector) (i j : Fin 3) (x : PacketTorus),
        ‖periodicAffineReceiverFourierKernel k E gate q i j x‖ ≤
          C * G * (R * Real.sqrt R) / (1 + (R * ‖x‖ + frequencyMagnitude q / R)) ^ m := by
  obtain ⟨A, hA, hspace⟩ := norm_periodicAffineReceiverFourierKernel_le_of_gate_differences m
  obtain ⟨B, _, hfreq⟩ := norm_periodicAffineReceiverFourierKernel_le_modulation m
  let C := max A B
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨(2 : ℝ) ^ m * C, by positivity, ?_⟩
  intro k hk E gate G hG hg R hgate q i j x
  have hR : 0 < R := periodicDyadicScale_pos k
  have hzero (n : WaveVector) (_ : n ∈ periodicDyadicBandModes k) : ‖gate n‖ ≤ G := by
    simpa only [Function.iterate_zero_apply, pow_zero, div_one] using hgate 0 (Nat.zero_le m) 0 n
  have hmono {a b : ℝ} (h : a ≤ b) : a * G * (R * Real.sqrt R) ≤ b * G * (R * Real.sqrt R) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hG) (by positivity)
  have h₁ := (hspace hk E gate hG hg hgate q i j x).trans
    (div_le_div_of_nonneg_right (hmono (le_max_left A B)) (by positivity))
  have h₂ := (hfreq hk E gate hG hzero q i j x).trans
    (div_le_div_of_nonneg_right (hmono (le_max_right A B)) (by positivity [frequencyMagnitude_nonneg q]))
  simpa only [mul_assoc] using le_mixed_radial_of_le m (mul_nonneg hR.le (norm_nonneg x))
    (div_nonneg (frequencyMagnitude_nonneg q) hR.le) (by positivity : 0 ≤ C * G * (R * Real.sqrt R)) h₁ h₂

/-- A finite smooth dyadic gate gives the exact Gaussian/Leray receiver
    kernel simultaneous spatial and modulation decay at every order. -/
theorem norm_periodicAffineReceiverFourierKernel_squareGate_le_phase (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (E : Finset WaveVector) (J : Finset ℤ),
      (∀ n ∈ periodicDyadicBandModes k, n ∉ E → periodicDyadicReceiverSquareGate J n = 0) →
      ∀ (q : WaveVector) (i j : Fin 3) (x : PacketTorus),
        let R := periodicDyadicScale k
        ‖periodicAffineReceiverFourierKernel k E (periodicDyadicReceiverSquareGate J) q i j x‖ ≤
          C * (R * Real.sqrt R) / (1 + (R * ‖x‖ + frequencyMagnitude q / R)) ^ m := by
  obtain ⟨A, hA, hspace⟩ := norm_periodicAffineReceiverFourierKernel_squareGate_le m
  obtain ⟨B, hB, hfreq⟩ := norm_periodicAffineReceiverFourierKernel_le_modulation m
  let C := max A B
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨(2 : ℝ) ^ m * C, by positivity, ?_⟩
  intro k hk E J hg q i j x R
  let d := R * ‖x‖
  let f := frequencyMagnitude q / R
  let K := ‖periodicAffineReceiverFourierKernel k E (periodicDyadicReceiverSquareGate J) q i j x‖
  have hR : 0 < R := periodicDyadicScale_pos k
  have hd : 0 ≤ d := mul_nonneg hR.le (norm_nonneg _)
  have hf : 0 ≤ f := div_nonneg (frequencyMagnitude_nonneg q) hR.le
  have hsum {a : ℝ} (ha : 0 ≤ a) (hle : 1 + (d + f) ≤ 2 * (1 + a))
      (hK : K ≤ C * (R * Real.sqrt R) / (1 + a) ^ m) :
      K ≤ ((2 : ℝ) ^ m * C) * (R * Real.sqrt R) / (1 + (d + f)) ^ m := by
    refine hK.trans ((div_le_div_iff₀ (pow_pos (by positivity) _) (pow_pos (by positivity) _)).2 ?_)
    have hp : (1 + (d + f)) ^ m ≤ (2 : ℝ) ^ m * (1 + a) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hle _
    exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ C * (R * Real.sqrt R))).trans_eq (by ring)
  rcases le_total d f with h | h
  · apply hsum hf (by linarith)
    have hF := hfreq hk E (periodicDyadicReceiverSquareGate J) zero_le_one
      (fun n _ => norm_periodicDyadicReceiverSquareGate_le_one J n) q i j x
    have h' : K ≤ B * (R * Real.sqrt R) / (1 + f) ^ m := by simpa only [mul_one] using hF
    exact h'.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity)) (by positivity))
  · apply hsum hd (by linarith)
    exact (hspace hk E J hg q i j x).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity)) (by positivity))

end NavierStokes
