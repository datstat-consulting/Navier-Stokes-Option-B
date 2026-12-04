import PeriodicCollarParentCenteredPhaseDerivatives

open Set
open scoped ContDiff

namespace NavierStokes

/-- The continuum terminal atom with its centered phase and the scalar
    Gaussian normalization kept outside the symbol. -/
noncomputable def terminalCenteredGradientGaussianProfile (i j : Fin 3) (q displacement ξ : Space) : ℂ :=
  (terminalGradientGaussianProfile i j q ξ : ℂ) * terminalCenteredFrequencyPhase displacement ξ

theorem contDiff_terminalCenteredGradientGaussianProfile (i j : Fin 3) (q displacement : Space) :
    ContDiff ℝ ∞ (terminalCenteredGradientGaussianProfile i j q displacement) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_terminalGradientGaussianProfile i j q)).mul
    (contDiff_terminalCenteredFrequencyPhase displacement)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4300000 in
/-- Centering the phase at the selected chart keeps every required
    Fourier derivative of the atom uniformly bounded with the same
    Gaussian modulation envelope. -/
theorem exists_norm_iteratedFDeriv_terminalCenteredGradientGaussianProfile_le (m N : ℕ) (A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (i j : Fin 3) (q displacement ξ : Space), ‖displacement‖ ≤ A →
      ‖iteratedFDeriv ℝ m (terminalCenteredGradientGaussianProfile i j q displacement) ξ‖ ≤
        C / (1 + (2 * Real.pi) * ‖q‖) ^ N := by
  classical
  let R := 6 / (2 * Real.pi)
  choose G hG hGD using fun r : ℕ => exists_norm_iteratedFDeriv_terminalGradientGaussianProfile_le r N
  choose B hB hBD using fun r : ℕ => exists_norm_iteratedFDeriv_terminalCenteredFrequencyPhase_le r A R
  let D := ∑ r ∈ Finset.range (m + 1), G r
  let P := ∑ r ∈ Finset.range (m + 1), B r
  let S := ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ)
  let C := S * D * P
  have hD : 0 ≤ D := Finset.sum_nonneg fun r _ => hG r
  have hP : 0 ≤ P := Finset.sum_nonneg fun r _ => hB r
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro i j q displacement ξ hDisplacement
  let f (x : Space) := terminalGradientGaussianProfile i j q x
  let g (x : Space) : ℂ := f x
  let p := terminalCenteredFrequencyPhase displacement
  let Q := (1 + (2 * Real.pi) * ‖q‖) ^ N
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  by_cases hξ : ξ ∈ tsupport f
  · have hR := norm_le_of_mem_tsupport_terminalGradientGaussianProfile i j q hξ
    have hf : ContDiff ℝ ∞ f := contDiff_terminalGradientGaussianProfile i j q
    have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf
    have hp : ContDiff ℝ ∞ p := contDiff_terminalCenteredFrequencyPhase displacement
    have hG' (r : ℕ) (hr : r ≤ m) : ‖iteratedFDeriv ℝ r g ξ‖ ≤ D / Q := by
      have hEq : ‖iteratedFDeriv ℝ r g ξ‖ = ‖iteratedFDeriv ℝ r f ξ‖ :=
        Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (i := r) (by exact_mod_cast le_top)
      rw [hEq]
      exact (hGD r i j q ξ).trans (div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun k _ => hG k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))) hQ.le)
    have hP' (r : ℕ) (hr : r ≤ m) : ‖iteratedFDeriv ℝ r p ξ‖ ≤ P :=
      (hBD r displacement ξ hDisplacement hR).trans
        (Finset.single_le_sum (fun k _ => hB k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    change ‖iteratedFDeriv ℝ m (fun x => g x * p x) ξ‖ ≤ C / Q
    refine (norm_iteratedFDeriv_mul_le hg hp ξ (n := m) (by exact_mod_cast le_top)).trans ?_
    calc
      _ ≤ ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * (D / Q) * P := by
        refine Finset.sum_le_sum fun r hr => ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hG' r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))) (Nat.cast_nonneg _))
          (hP' _ (Nat.sub_le _ _)) (norm_nonneg (iteratedFDeriv ℝ (m - r) p ξ))
          (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hD hQ.le))
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        change S * (D / Q) * P = C / Q
        dsimp only [C]
        ring
  · have hSupp : tsupport (fun x => g x * p x) ⊆ tsupport f := by
      refine tsupport_mul_subset_left.trans (closure_mono fun x hx hf₀ => hx ?_)
      simp only [g, hf₀, Complex.ofReal_zero]
    have hOut : ξ ∉ tsupport (iteratedFDeriv ℝ m (fun x => g x * p x)) :=
      fun h => hξ (hSupp (tsupport_iteratedFDeriv_subset m h))
    change ‖iteratedFDeriv ℝ m (fun x => g x * p x) ξ‖ ≤ _
    rw [image_eq_zero_of_notMem_tsupport hOut, norm_zero]
    positivity

/-- The centered exact atom, with the physical period-cell and Gaussian
    normalizations of the sampled registry. -/
noncomputable def terminalCenteredAtomFourierProfile
    (z : PeriodicDiscretePhase periodicDyadicGridSize) (anchor center : Space) (i j : Fin 3) (ξ : Space) : ℂ :=
  let R := periodicDyadicScale z.1
  let q : Space := fun l => (z.2.2 l : ℝ) / R
  (↑(periodicConvectionGridAmplitude z.1 * R / periodicGaussianNormalization R) : ℂ) •
    terminalCenteredGradientGaussianProfile i j q (R • (anchor - center)) ξ

theorem contDiff_terminalCenteredAtomFourierProfile
    (z : PeriodicDiscretePhase periodicDyadicGridSize) (anchor center : Space) (i j : Fin 3) :
    ContDiff ℝ ∞ (terminalCenteredAtomFourierProfile z anchor center i j) := by
  unfold terminalCenteredAtomFourierProfile
  exact (contDiff_terminalCenteredGradientGaussianProfile i j _ _).const_smul _

private theorem frequencyMagnitude_div_le_cubical {R : ℝ} (hR : 0 < R) (n : WaveVector) :
    frequencyMagnitude n / R ≤ 3 * ((2 * Real.pi) * ‖((fun i => (n i : ℝ) / R) : Space)‖) := by
  let y : Space := fun i => (n i : ℝ) / R
  have hSq : (∑ i : Fin 3, (y i) ^ 2) ≤ (3 * ‖y‖) ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 3, ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (y i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm y i) _
      _ ≤ _ := by simp [nsmul_eq_mul]; nlinarith only [sq_nonneg ‖y‖]
  have hRoot := Real.sqrt_le_sqrt hSq
  rw [Real.sqrt_sq (by positivity)] at hRoot
  have hArg : (∑ i : Fin 3, (y i) ^ 2) = waveLengthSq n / R ^ 2 := by
    simp only [y, div_pow, ← Finset.sum_div, waveLengthSq]
  rw [hArg, Real.sqrt_div (waveLengthSq_nonneg _), Real.sqrt_sq hR.le] at hRoot
  change (2 * Real.pi * Real.sqrt (waveLengthSq n)) / R ≤ 3 * ((2 * Real.pi) * ‖y‖)
  rw [mul_div_assoc, mul_left_comm 3 (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left hRoot (by positivity)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4700000 in
/-- The derivatives of the actual centered continuum atom are bounded
    by the modulation weights on the sampled shell. -/
theorem exists_norm_iteratedFDeriv_terminalCenteredAtomFourierProfile_le (m N : ℕ) (A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (z : PeriodicDiscretePhase periodicDyadicGridSize) (anchor center : Space)
      (i j : Fin 3) (ξ : Space), periodicDyadicScale z.1 * ‖anchor - center‖ ≤ A →
      let R := periodicDyadicScale z.1
      ‖iteratedFDeriv ℝ m (terminalCenteredAtomFourierProfile z anchor center i j) ξ‖ ≤
        C * periodicConvectionGridAmplitude z.1 /
          (Real.sqrt R * (1 + frequencyMagnitude z.2.2 / R) ^ N) := by
  obtain ⟨C, hC, hProfile⟩ := exists_norm_iteratedFDeriv_terminalCenteredGradientGaussianProfile_le m N A
  let B := periodicGaussianDecayConstant 0
  have hB : 0 ≤ B := (periodicGaussianDecayConstant_pos 0).le
  refine ⟨C * (3 : ℝ) ^ N * B, by positivity, ?_⟩
  intro z anchor center i j ξ hCenter R
  let q : Space := fun l => (z.2.2 l : ℝ) / R
  let d := R • (anchor - center)
  let σ := periodicConvectionGridAmplitude z.1
  have hR : 0 < R := periodicDyadicScale_pos _
  have hσ : 0 ≤ σ := periodicConvectionGridAmplitude_nonneg _
  have hd : ‖d‖ ≤ A := by simpa only [d, norm_smul, Real.norm_of_nonneg hR.le] using hCenter
  have hN := norm_mFourierCoeff_periodicGaussianWindow_le hR 0 (0 : WaveVector)
  rw [mFourierCoeff_periodicGaussianWindow hR] at hN
  have hN' : |1 / periodicGaussianNormalization R| ≤ B / (R * Real.sqrt R) := by
    simpa [periodicGaussianCoeff, periodicGaussianProfile, frequencyMagnitude, B, waveLengthSq,
      Complex.norm_real, Real.norm_eq_abs] using hN
  have hNorm : ‖(↑(σ * R / periodicGaussianNormalization R) : ℂ)‖ ≤ B * σ / Real.sqrt R := by
    rw [Complex.norm_real, Real.norm_eq_abs, show σ * R / periodicGaussianNormalization R =
      (σ * R) * (1 / periodicGaussianNormalization R) by ring, abs_mul, abs_of_nonneg (mul_nonneg hσ hR.le)]
    refine (mul_le_mul_of_nonneg_left hN' (mul_nonneg hσ hR.le)).trans_eq ?_
    field_simp [hR.ne', (Real.sqrt_pos.mpr hR).ne']
  have hQ : 0 < (1 + (2 * Real.pi) * ‖q‖) ^ N := by positivity
  have hM : 0 < (1 + frequencyMagnitude z.2.2 / R) ^ N := by positivity [frequencyMagnitude_nonneg z.2.2]
  have hWeight : C / (1 + (2 * Real.pi) * ‖q‖) ^ N ≤ (C * (3 : ℝ) ^ N) / (1 + frequencyMagnitude z.2.2 / R) ^ N := by
    apply (div_le_div_iff₀ hQ hM).mpr
    have hScale := frequencyMagnitude_div_le_cubical hR z.2.2
    have hScale' : 1 + frequencyMagnitude z.2.2 / R ≤ 3 * (1 + (2 * Real.pi) * ‖q‖) := by
      nlinarith only [hScale]
    have hh := pow_le_pow_left₀ (by positivity [frequencyMagnitude_nonneg z.2.2]) hScale' N
    rw [mul_pow] at hh
    exact (mul_le_mul_of_nonneg_left hh hC).trans_eq (by ring)
  have hDiff : ContDiffAt ℝ (m : WithTop ℕ∞) (terminalCenteredGradientGaussianProfile i j q d) ξ :=
    ((contDiff_terminalCenteredGradientGaussianProfile i j q d).of_le (by exact_mod_cast le_top)).contDiffAt
  change ‖iteratedFDeriv ℝ m ((↑(σ * R / periodicGaussianNormalization R) : ℂ) •
    terminalCenteredGradientGaussianProfile i j q d) ξ‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hDiff, norm_smul]
  refine (mul_le_mul hNorm ((hProfile i j q d ξ hd).trans hWeight) (norm_nonneg _)
    (div_nonneg (mul_nonneg hB hσ) (Real.sqrt_nonneg _))).trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms exists_norm_iteratedFDeriv_terminalCenteredGradientGaussianProfile_le
#print axioms exists_norm_iteratedFDeriv_terminalCenteredAtomFourierProfile_le

end NavierStokes
