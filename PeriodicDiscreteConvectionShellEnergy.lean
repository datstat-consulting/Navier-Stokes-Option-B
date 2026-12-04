import PeriodicDiscreteConvectionRows
import PeriodicHighInputConvection

open scoped ENNReal

namespace NavierStokes

set_option maxHeartbeats 2400000 in
/-- A finite list of sampled labels in one shell is paid by the same
    shell energy as the continuous packet coefficients. -/
theorem sum_sq_norm_periodicDiscreteShell_le (k : ℤ) (f : PeriodicMeanZeroL2)
    (P : Finset (PeriodicConvectionGridPacket k)) :
    (∑ z ∈ P, ‖periodicDyadicDiscreteGaussianIsometry f ⟨k, z⟩‖ ^ 2) ≤
      ‖periodicDyadicUnmaskedShellCoefficients k f‖ ^ 2 := by
  let g := periodicGaussianWindow (periodicDyadicScale k)
  let S := periodicDyadicBandModes k
  let p := periodicDyadicBand k
  let c (z : PeriodicConvectionGridPacket k) := periodicDiscreteBandTransform g S p (f : PeriodicSignalL2) z
  have hsum := tsum_sq_periodicDiscreteBandTransform g
    (lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)) S
    (periodicDyadicBand_injOn_periodicGrid k) p (f : PeriodicSignalL2)
  have hnorm : (∑' n, periodicBandWeight S p n * periodicModePower f n) =
      ENNReal.ofReal (‖periodicDyadicUnmaskedShellCoefficients k f‖ ^ 2) := by
    rw [tsum_eq_sum (s := S) (fun n hn => by simp [periodicBandWeight, hn]),
      periodicDyadicUnmaskedShellCoefficients, LinearIsometry.norm_map, periodicFourierBand,
      norm_sq_periodicModeSynthesis, ENNReal.ofReal_sum_of_nonneg (fun n _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [S, p, periodicBandWeight, if_pos hn, periodicModePower, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm]
  change (∑ z ∈ P, ‖c z‖ ^ 2) ≤ _
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => sq_nonneg _)]
  conv_lhs => simp only [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm]
  exact (ENNReal.sum_le_tsum P).trans (hsum.trans hnorm).le

private theorem sqrt_sum_sq_norm_periodicDiscreteShell_le (k : ℤ) (f : PeriodicMeanZeroL2)
    (P : Finset (PeriodicConvectionGridPacket k)) :
    Real.sqrt (∑ z ∈ P, ‖periodicDyadicDiscreteGaussianIsometry f ⟨k, z⟩‖ ^ 2) ≤
      ‖periodicDyadicUnmaskedShellCoefficients k f‖ := by
  have h := Real.sqrt_le_sqrt (sum_sq_norm_periodicDiscreteShell_le k f P)
  rwa [Real.sqrt_sq (norm_nonneg _)] at h

/-- The sampled input shell norms above a frequency floor sum with one
    inverse floor and the gradient energy of the same input section. -/
theorem sum_norm_periodicDiscreteShell_le_of_frequency_lower
    (S : Finset ℕ) (D : Finset WaveVector) (c : WaveVector → ℂ)
    (f : PeriodicMeanZeroL2) (hf : (f : PeriodicSignalL2) = periodicModeSynthesis D c)
    (P : (k : ℕ) → Finset (PeriodicConvectionGridPacket k)) (cut : ℕ)
    (hc : ∀ n ∈ D, c n ≠ 0 → 4 * (2 : ℝ) ^ cut ≤ frequencyMagnitude n) :
    (∑ k ∈ S, Real.sqrt (∑ z ∈ P k, ‖periodicDyadicDiscreteGaussianIsometry f ⟨k, z⟩‖ ^ 2)) ≤
      2 * ((2 : ℝ) ^ cut)⁻¹ * Real.sqrt (∑ n ∈ D, (frequencyMagnitude n * ‖c n‖) ^ 2) := by
  have h (k : ℕ) : Real.sqrt (∑ z ∈ P k, ‖periodicDyadicDiscreteGaussianIsometry f ⟨k, z⟩‖ ^ 2) ≤
      ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖ := by
    rw [← hf]
    exact sqrt_sum_sq_norm_periodicDiscreteShell_le k f (P k)
  exact (Finset.sum_le_sum fun k _ => h k).trans
    (sum_norm_periodicDyadicUnmaskedShellCoefficients_le_of_frequency_lower S D c cut hc)

/-- The sampled output shell norms use the upper frequency cap and the
    ordinary energy of the same output section. -/
theorem sum_outputScale_mul_norm_periodicDiscreteShell_le_of_frequency_upper
    (S : Finset ℕ) (D : Finset WaveVector) (c : WaveVector → ℂ)
    (f : PeriodicMeanZeroL2) (hf : (f : PeriodicSignalL2) = periodicModeSynthesis D c)
    (J : (k : ℕ) → Finset (PeriodicConvectionGridPacket k)) {P : ℝ} (hP : 0 ≤ P)
    (hc : ∀ n ∈ D, c n ≠ 0 → frequencyMagnitude n ≤ P) :
    (∑ k ∈ S, ((2 : ℝ) ^ k) ^ 2 * Real.sqrt ((2 : ℝ) ^ k) *
      Real.sqrt (∑ z ∈ J k, ‖periodicDyadicDiscreteGaussianIsometry f ⟨k, z⟩‖ ^ 2)) ≤
      2 * (P ^ 2 * Real.sqrt P) * Real.sqrt (∑ n ∈ D, ‖c n‖ ^ 2) := by
  have h (k : ℕ) : Real.sqrt (∑ z ∈ J k, ‖periodicDyadicDiscreteGaussianIsometry f ⟨k, z⟩‖ ^ 2) ≤
      ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖ := by
    rw [← hf]
    exact sqrt_sum_sq_norm_periodicDiscreteShell_le k f (J k)
  exact (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (by positivity)).trans
    (sum_outputScale_mul_norm_periodicDyadicUnmaskedShellCoefficients_le_of_frequency_upper S D c hP hc)

end NavierStokes
