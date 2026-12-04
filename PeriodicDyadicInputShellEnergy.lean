import PeriodicConvectionCollar
import PeriodicConvectionSynthesis
import RecurrentFourierFrontier

namespace NavierStokes

/-- A contractive mode restriction of the physical velocity pays for a packet
    shell using only the Fourier energy of the frequencies in that shell. -/
theorem norm_sq_periodicDyadicUnmaskedShellCoefficients_le_inputModeEnergy
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (gate : WaveVector → ℂ) (hgate : ∀ n ∈ E, ‖gate n‖ ≤ 1)
    (k : ℤ) (i : Fin 3) :
    ‖periodicDyadicUnmaskedShellCoefficients k (periodicSolenoidalSectionSignal E hE₀
      (fun n => gate n • velocityFourierCoeff u n) i)‖ ^ 2 ≤
      ∑ n ∈ periodicDyadicBandModes k, velocityModeEnergy u n := by
  let c (n : WaveVector) := gate n • velocityFourierCoeff u n
  change ‖periodicDyadicUnmaskedShellCoefficients k
    (periodicModeSynthesis E fun n => lerayMode n (c n) i)‖ ^ 2 ≤ _
  unfold periodicDyadicUnmaskedShellCoefficients
  rw [LinearIsometry.norm_map, periodicFourierBand, norm_sq_periodicModeSynthesis]
  apply Finset.sum_le_sum
  intro n _
  rw [mFourierCoeff_periodicModeSynthesis]
  by_cases hn : n ∈ E
  · have hsol : waveDot n (c n) = 0 := by
      simp [c, waveDot_smul, velocityFourierCoeff_solenoidal hu n]
    rw [if_pos hn, lerayMode_of_solenoidal hsol, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcoef : ‖c n i‖ ≤ ‖velocityFourierCoeff u n i‖ := by
      rw [show c n i = gate n • velocityFourierCoeff u n i by rfl, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hgate n hn)
    have hband : |periodicDyadicBand k n| * ‖c n i‖ ≤ ‖c n i‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (abs_periodicDyadicBand_le_one k n)
    exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hband.trans hcoef) 2).trans
      (Finset.single_le_sum (fun j _ => sq_nonneg (‖velocityFourierCoeff u n j‖)) (Finset.mem_univ i))
  · simpa [hn] using velocityModeEnergy_nonneg u n

end NavierStokes
