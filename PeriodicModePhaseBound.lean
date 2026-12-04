import PeriodicAffineReceiverScaledBound

namespace NavierStokes

/-- The Fourier phase gradient is bounded by the physical frequency. -/
theorem norm_modePhase_le_three_frequency (n : WaveVector) :
    ‖modePhase n‖ ≤ 3 * frequencyMagnitude n := by
  have hsize : waveSize n ≤ 3 * Real.sqrt (waveLengthSq n) := by
    calc
      _ ≤ ∑ _ : Fin 3, Real.sqrt (waveLengthSq n) := Finset.sum_le_sum fun i _ => wave_coordinate_le n i
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (2 * Real.pi) * waveSize n := norm_modePhase_le n
    _ ≤ (2 * Real.pi) * (3 * Real.sqrt (waveLengthSq n)) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = _ := by unfold frequencyMagnitude; ring

/-- A frequency cutoff controls every phase gradient in the cutoff. -/
theorem norm_modePhase_le_cutoff {M : ℝ} {n : WaveVector} (hn : n ∈ annularCutoffModes M) :
    ‖modePhase n‖ ≤ 3 * M := by
  exact (norm_modePhase_le_three_frequency n).trans (mul_le_mul_of_nonneg_left (mem_annularCutoffModes.mp hn).2 (by norm_num))

end NavierStokes
