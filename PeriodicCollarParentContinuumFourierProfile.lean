import PeriodicCollarParentCappedDetector
import PeriodicRecordedAffineTerminalCenteredImages
import PeriodicAnnularInverse

open Set
open scoped ContDiff

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private noncomputable def terminalGradientGaussianPhase (anchor : Space) (R : ℝ) (ξ : Space) : ℂ :=
  Complex.exp (-frequencyUnit * ∑ l : Fin 3, (R : ℂ) * (ξ l : ℂ) * (anchor l : ℂ))

private theorem contDiff_terminalGradientGaussianPhase (anchor : Space) (R : ℝ) :
    ContDiff ℝ ∞ (terminalGradientGaussianPhase anchor R) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (ContDiff.sum fun i _ =>
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))).mul contDiff_const))

private theorem terminalGradientGaussianPhase_sample (anchor : Space) {R : ℝ} (hR : 0 < R) (n : WaveVector) :
    terminalGradientGaussianPhase anchor R (fun l => (n l : ℝ) / R) = modeCharacter (-n) anchor := by
  unfold terminalGradientGaussianPhase modeCharacter
  congr 1
  rw [modePhase_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_div, Complex.ofReal_intCast]
  field_simp [Complex.ofReal_ne_zero.mpr hR.ne']

/-- A continuum Fourier profile for one actual gradient-weighted Gaussian
    detector. Its variable is measured in shell units. The torus
    normalization is left exact in its overall coefficient. -/
noncomputable def periodicTerminalAtomContinuumFourierProfile
    (z : GridPhase) (anchor : Space) (i j : Fin 3) (ξ : Space) : ℂ :=
  let R := periodicDyadicScale z.1
  let q : Space := fun l => (z.2.2 l : ℝ) / R
  (periodicConvectionGridAmplitude z.1 * R / periodicGaussianNormalization R : ℝ) *
    (terminalGradientGaussianProfile i j q ξ : ℂ) * terminalGradientGaussianPhase anchor R ξ

theorem contDiff_periodicTerminalAtomContinuumFourierProfile (z : GridPhase) (anchor : Space) (i j : Fin 3) :
    ContDiff ℝ ∞ (periodicTerminalAtomContinuumFourierProfile z anchor i j) := by
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_terminalGradientGaussianProfile i j _))).mul
    (contDiff_terminalGradientGaussianPhase anchor _)

theorem hasCompactSupport_periodicTerminalAtomContinuumFourierProfile (z : GridPhase) (anchor : Space) (i j : Fin 3) :
    HasCompactSupport (periodicTerminalAtomContinuumFourierProfile z anchor i j) := by
  have h := hasCompactSupport_terminalGradientGaussianProfile i j (fun l => (z.2.2 l : ℝ) / periodicDyadicScale z.1)
  exact ((h.comp_left Complex.ofReal_zero).mul_left).mul_right

/-- Center phases and Gaussian normalizations preserve transversality
    of the continuum velocity atom. -/
theorem sum_mul_periodicTerminalAtomContinuumFourierProfile_eq_zero
    (z : GridPhase) (anchor : Space) (j : Fin 3) (ξ : Space) :
    (∑ i : Fin 3, (ξ i : ℂ) * periodicTerminalAtomContinuumFourierProfile z anchor i j ξ) = 0 := by
  let R := periodicDyadicScale z.1
  let q : Space := fun l => (z.2.2 l : ℝ) / R
  let A : ℂ := (periodicConvectionGridAmplitude z.1 * R / periodicGaussianNormalization R : ℝ)
  let t := terminalGradientGaussianPhase anchor R ξ
  calc
    _ = (A * t) * (↑(∑ i : Fin 3, ξ i * terminalGradientGaussianProfile i j q ξ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        change _ * (_ * _ * t) = _
        ring
    _ = _ := by rw [sum_mul_terminalGradientGaussianProfile_eq_zero, Complex.ofReal_zero, mul_zero]

set_option maxHeartbeats 4200000 in
/-- The continuum profile retains the exact discrete grid weight and
    Gaussian normalization in its uniform Fourier modulation bound. -/
theorem norm_periodicTerminalAtomContinuumFourierProfile_le_modulation (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (z : GridPhase) (anchor : Space) (i j : Fin 3) (ξ : Space),
      let R := periodicDyadicScale z.1
      ‖periodicTerminalAtomContinuumFourierProfile z anchor i j ξ‖ ≤
        C * periodicConvectionGridAmplitude z.1 /
          (Real.sqrt R * (1 + frequencyMagnitude z.2.2 / R) ^ m) := by
  let A := 8 * ((5 : ℝ) ^ m * ((m.factorial : ℝ) * Real.exp 2))
  let B := periodicGaussianDecayConstant 0
  refine ⟨A * B, by positivity [periodicGaussianDecayConstant_pos 0], ?_⟩
  intro z anchor i j ξ R
  let q : Space := fun l => (z.2.2 l : ℝ) / R
  let σ := periodicConvectionGridAmplitude z.1
  have hR : 0 < R := periodicDyadicScale_pos _
  have hσ : 0 ≤ σ := periodicConvectionGridAmplitude_nonneg _
  have hScale : (2 * Real.pi) ^ 2 * ∑ l : Fin 3, (q l) ^ 2 = (frequencyMagnitude z.2.2 / R) ^ 2 := by
    simp only [q, frequencyMagnitude, div_pow, mul_pow, waveLengthSq, ← Finset.sum_div, mul_div_assoc]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun l _ => sq_nonneg (z.2.2 l : ℝ))]
  have hP := abs_terminalGradientGaussianProfile_le_modulation m i j q ξ
  rw [hScale, Real.sqrt_sq (div_nonneg (frequencyMagnitude_nonneg _) hR.le)] at hP
  have hN := norm_mFourierCoeff_periodicGaussianWindow_le hR 0 (0 : WaveVector)
  rw [mFourierCoeff_periodicGaussianWindow hR] at hN
  have hN' : |1 / periodicGaussianNormalization R| ≤ B / (R * Real.sqrt R) := by
    simpa [periodicGaussianCoeff, periodicGaussianProfile, frequencyMagnitude, B,
      waveLengthSq, Complex.norm_real, Real.norm_eq_abs] using hN
  have hPhase : ‖terminalGradientGaussianPhase anchor R ξ‖ = 1 := by
    rw [terminalGradientGaussianPhase, Complex.norm_exp]
    have hRe : (-frequencyUnit * ∑ l : Fin 3, (R : ℂ) * (ξ l : ℂ) * (anchor l : ℂ)).re = 0 := by
      simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      rw [Complex.mul_re]
      simp [frequencyUnit, Complex.neg_re]
    rw [hRe, Real.exp_zero]
  change ‖((σ * R / periodicGaussianNormalization R : ℝ) : ℂ) *
    (terminalGradientGaussianProfile i j q ξ : ℂ) * terminalGradientGaussianPhase anchor R ξ‖ ≤ _
  rw [norm_mul, hPhase, mul_one, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    show σ * R / periodicGaussianNormalization R = (σ * R) * (1 / periodicGaussianNormalization R) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg hσ hR.le)]
  calc
    _ ≤ ((σ * R) * (B / (R * Real.sqrt R))) *
        (A / (1 + frequencyMagnitude z.2.2 / R) ^ m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN' (mul_nonneg hσ hR.le)) hP (abs_nonneg _)
        (by positivity [periodicGaussianDecayConstant_pos 0])
    _ = _ := by
      have hFreq : 0 < (1 + frequencyMagnitude z.2.2 / R) ^ m := by positivity [frequencyMagnitude_nonneg z.2.2]
      field_simp [hR.ne', (Real.sqrt_pos.mpr hR).ne', hFreq.ne']
      <;> ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- At every physical lattice frequency, the continuum profile samples
    the exact registered Gaussian/Leray velocity atom. -/
theorem periodicTerminalAtomContinuumFourierProfile_sample
    (z : GridPhase) (anchor : Space) (hAnchor : torusPoint anchor = periodicPacketGridPoint z.2.1)
    (i j : Fin 3) (n : WaveVector) :
    periodicTerminalAtomContinuumFourierProfile z anchor i j (fun l => (n l : ℝ) / periodicDyadicScale z.1) =
      (frequencyMagnitude n : ℂ) * periodicDiscreteSolenoidalPacketModes z (Pi.single j (1 : ℂ)) n i := by
  let R := periodicDyadicScale z.1
  have hR : 0 < R := periodicDyadicScale_pos _
  dsimp only [periodicTerminalAtomContinuumFourierProfile]
  by_cases hn : n ∈ periodicDyadicBandModes z.1
  · have hPhase : modeCharacter (-n) anchor = UnitAddTorus.mFourier (-n) (periodicPacketGridPoint z.2.1) :=
      (modeCharacter_eq_mFourier (-n) anchor).trans (congrArg (UnitAddTorus.mFourier (-n)) hAnchor)
    rw [terminalGradientGaussianProfile_sample i j z.1 n z.2.2 hn,
      terminalGradientGaussianPhase_sample anchor hR, hPhase,
      periodicDiscreteSolenoidalPacketModes_eq, periodicSolenoidalPacketModes_eq, if_pos hn,
      mFourierCoeff_periodicGaussianWindow hR]
    have hL := periodicAnnularLeraySymbol_apply i z.1 n (Pi.single j (1 : ℂ))
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hL
    push_cast
    rw [hL]
    simp only [Pi.smul_apply, smul_eq_mul, periodicConvectionGridPhase, periodicGaussianCoeff]
    push_cast
    dsimp only [R]
    have hRC : (↑(periodicDyadicScale z.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (periodicDyadicScale_pos _).ne'
    field_simp [hRC]
  · simp only [terminalGradientGaussianProfile_sample_eq_zero_of_notMem i j z.1 n z.2.2 hn,
      Complex.ofReal_zero, mul_zero, zero_mul, periodicDiscreteSolenoidalPacketModes_eq,
      periodicSolenoidalPacketModes_eq, if_neg hn, smul_zero, Pi.zero_apply]

#print axioms contDiff_periodicTerminalAtomContinuumFourierProfile
#print axioms hasCompactSupport_periodicTerminalAtomContinuumFourierProfile
#print axioms sum_mul_periodicTerminalAtomContinuumFourierProfile_eq_zero
#print axioms norm_periodicTerminalAtomContinuumFourierProfile_le_modulation
#print axioms periodicTerminalAtomContinuumFourierProfile_sample

end NavierStokes
