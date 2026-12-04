import PeriodicLowFrequencyAffine
import FourierRecovery

open MeasureTheory Set
open scoped ComplexConjugate

namespace NavierStokes

/-- The low-frequency polynomial has the exact complex Fourier expansion,
    including the reality constraint. -/
theorem complex_periodicLowFrequencyVelocity_eq_sum
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (M : ℝ) (x : Space) (j : Fin 3) :
    (periodicLowFrequencyVelocity M u x j : ℂ) =
      ∑ n ∈ annularCutoffModes M, velocityFourierCoeff u n j * modeCharacter n x := by
  classical
  let D := annularCutoffModes M
  let c (n : WaveVector) := if n ∈ D then velocityFourierCoeff u n else 0
  have hc : Summable (fun n => ‖c n‖) :=
    summable_of_ne_finset_zero (s := D) fun n hn => by simp [c, hn]
  have hreal (n : WaveVector) : c (-n) = conjugateVelocity (c n) := by
    have hneg : -n ∈ D ↔ n ∈ D := by
      simp only [D, mem_annularCutoffModes, neg_ne_zero, frequencyMagnitude_neg]
    by_cases hn : n ∈ D
    · simpa only [c, if_pos hn, if_pos (hneg.mpr hn)] using velocityFourierCoeff_hermitian hu n
    · simp only [c, if_neg hn, if_neg (fun h => hn (hneg.mp h)), conjugateVelocity_zero]
  have hf : velocityFourierSeries c x j = scalarPolynomial D (fun n => velocityFourierCoeff u n j) x := by
    change (∑' n, c n j * modeCharacter n x) = _
    rw [tsum_eq_sum (s := D) fun n hn => by simp [c, hn]]
    exact Finset.sum_congr rfl fun n hn => by simp [c, hn]
  have heq : (periodicLowFrequencyVelocity M u x j : ℂ) =
      scalarPolynomial D (fun n => velocityFourierCoeff u n j) x := by
    apply Complex.ext
    · simp [periodicLowFrequencyVelocity, D]
    · rw [← hf, Complex.ofReal_im, velocityFourierSeries_im_zero hc hreal]
  simpa [scalarPolynomial, D] using heq

/-- The physical velocity left after the low-frequency subtraction is
    exactly the Fourier series over the complementary input modes. -/
theorem complex_periodicHighFrequencyVelocity_eq_tsum
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (M : ℝ) (x : Space) (j : Fin 3) :
    ((u x j - periodicLowFrequencyVelocity M u x j : ℝ) : ℂ) =
      ∑' n : {n : WaveVector // n ∉ annularCutoffModes M},
        velocityFourierCoeff u n.1 j * modeCharacter n.1 x := by
  let c := velocityFourierCoeff u
  let D := annularCutoffModes M
  let g (n : WaveVector) := c n j * modeCharacter n x
  have hc : Summable (fun n => ‖c n‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hu 0
  have hg : Summable (fun n => ‖g n‖) := hc.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
    simp only [g, norm_mul, norm_modeCharacter, mul_one]
    exact norm_le_pi_norm (c n) j
  have hfull : (∑' n, g n) = (u x j : ℂ) := by
    have h := congrFun (velocityFourierSeries_initial hu x) j
    simpa only [velocityFourierSeries, complexifyVelocity_apply, g, c] using h
  have hlow : (periodicLowFrequencyVelocity M u x j : ℂ) = ∑ n ∈ D, g n := by
    simpa only [D, g, c] using complex_periodicLowFrequencyVelocity_eq_sum hu M x j
  have hsplit := hg.of_norm.sum_add_tsum_subtype_compl D
  rw [Complex.ofReal_sub, hlow, ← hfull, ← hsplit]
  simpa only [add_sub_cancel_left, D, g, c]

end NavierStokes
