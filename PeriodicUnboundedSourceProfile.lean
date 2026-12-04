import PeriodicFiniteSourceTest

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

/-- Every finite input restriction of an output-derivative multiplier is
    controlled by the full half-derivative energy of its output profile. -/
theorem sum_periodicSourceKernelWeight_le_output_profile
    (J : Finset PeriodicSourceIndex) (H : PeriodicSourceIndex → ℂ) (Z : WaveVector → ℝ) (A : ℝ)
    (hZ : Summable (fun k => frequencyMagnitude k * Z k ^ 2))
    (hH : ∀ z, ‖H z‖ ≤ A * frequencyMagnitude (z.1.1 + z.2.1) * Z (z.1.1 + z.2.1)) :
    (∑ z ∈ J, periodicSourceKernelWeight H z) ≤
      360 * A ^ 2 * ∑' k, frequencyMagnitude k * Z k ^ 2 := by
  classical
  have hzero (z : PeriodicSourceIndex) (hz : z.1.1 + z.2.1 = 0) : H z = 0 := by
    have hω : frequencyMagnitude (z.1.1 + z.2.1) = 0 := by
      rw [hz]
      simp [frequencyMagnitude, waveLengthSq]
    have h := hH z
    rw [hω] at h
    have hnorm : ‖H z‖ = 0 := le_antisymm (by simpa only [mul_zero, zero_mul] using h) (norm_nonneg _)
    exact norm_eq_zero.mp hnorm
  let J' := J.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.1.1 + z.2.1 ≠ 0
  let O := J'.image fun z => z.1.1 + z.2.1
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ J') :
      z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z.1.1 + z.2.1 ≠ 0 := (Finset.mem_filter.mp hz).2
  have hO : (0 : WaveVector) ∉ O := by
    intro hz
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hz
    exact (hJ z hz).2.2 heq
  have hfinite := norm_sq_finitePeriodicSourceTest_le_output_profile (scale := 1) (by norm_num) J' O
    (fun z hz => ⟨(hJ z hz).1, (hJ z hz).2.1⟩) hO H Z
    (fun z hz => Finset.mem_image_of_mem _ hz) (fun z _ => hH z)
  rw [norm_sq_finitePeriodicSourceTest (by norm_num) J' (fun z hz => ⟨(hJ z hz).1, (hJ z hz).2.1⟩)] at hfinite
  have hfiltered : (∑ z ∈ J, periodicSourceKernelWeight H z) = ∑ z ∈ J', periodicSourceKernelWeight H z := by
    rw [show J' = _ from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hm : z.1.1 = 0
    · simp [periodicSourceKernelWeight, hm, frequencyMagnitude, waveLengthSq]
    by_cases hn : z.2.1 = 0
    · simp [periodicSourceKernelWeight, hm, hn, frequencyMagnitude, waveLengthSq]
    by_cases hk : z.1.1 + z.2.1 = 0
    · simp [periodicSourceKernelWeight, hm, hn, hk, hzero z hk]
    · simp [hm, hn, hk]
  rw [hfiltered]
  calc
    _ ≤ 360 * A ^ 2 * ∑ k ∈ O, frequencyMagnitude k * Z k ^ 2 := by
      simpa only [periodicSourceKernelWeight, one_pow, one_mul, mul_one] using hfinite
    _ ≤ 360 * A ^ 2 * ∑' k, frequencyMagnitude k * Z k ^ 2 :=
      mul_le_mul_of_nonneg_left (hZ.sum_le_tsum O (fun k _ => mul_nonneg (frequencyMagnitude_nonneg k) (sq_nonneg _))) (by positivity)

/-- The convection multiplier with an arbitrary selector on the first
    input. The selector can represent the high-frequency advecting field. -/
noncomputable def periodicSelectedConvectionKernel
    (S : Set WaveVector) (v : WaveVector → ComplexVelocity) : PeriodicSourceIndex → ℂ :=
  {z : PeriodicSourceIndex | z.1.1 ∈ S}.indicator fun z =>
    frequencyUnit * ((z.1.1 + z.2.1) z.1.2 : ℂ) *
      (starRingEnd ℂ) (v (z.1.1 + z.2.1) z.2.2)

theorem norm_periodicSelectedConvectionKernel_le
    (S : Set WaveVector) (v : WaveVector → ComplexVelocity) (z : PeriodicSourceIndex) :
    ‖periodicSelectedConvectionKernel S v z‖ ≤
      1 * frequencyMagnitude (z.1.1 + z.2.1) * ‖v (z.1.1 + z.2.1)‖ := by
  classical
  by_cases hz : z.1.1 ∈ S
  · let k := z.1.1 + z.2.1
    change ‖({z : PeriodicSourceIndex | z.1.1 ∈ S}.indicator
      (fun z => frequencyUnit * ((z.1.1 + z.2.1) z.1.2 : ℂ) *
        (starRingEnd ℂ) (v (z.1.1 + z.2.1) z.2.2)) z)‖ ≤ _
    rw [Set.indicator_of_mem (show z ∈ {q : PeriodicSourceIndex | q.1.1 ∈ S} from hz)]
    change ‖frequencyUnit * (k z.1.2 : ℂ) * (starRingEnd ℂ) (v k z.2.2)‖ ≤ _
    simp only [norm_mul, norm_frequencyUnit, ← Complex.ofReal_intCast, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_conj, one_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (wave_coordinate_le k z.1.2) (by positivity))
      (norm_le_pi_norm (v k) z.2.2) (norm_nonneg _) (frequencyMagnitude_nonneg _)
  · have hn : 0 ≤ frequencyMagnitude (z.1.1 + z.2.1) * ‖v (z.1.1 + z.2.1)‖ :=
      mul_nonneg (frequencyMagnitude_nonneg _) (norm_nonneg _)
    simpa [periodicSelectedConvectionKernel, hz] using hn

/-- The profile estimate extends from finite restrictions to all input pairs. -/
theorem summable_periodicSourceKernelWeight_of_output_profile
    (H : PeriodicSourceIndex → ℂ) (Z : WaveVector → ℝ) (A : ℝ)
    (hZ : Summable (fun k => frequencyMagnitude k * Z k ^ 2))
    (hH : ∀ z, ‖H z‖ ≤ A * frequencyMagnitude (z.1.1 + z.2.1) * Z (z.1.1 + z.2.1)) :
    Summable (periodicSourceKernelWeight H) :=
  summable_of_sum_le (fun z => by unfold periodicSourceKernelWeight; positivity)
    (fun J => sum_periodicSourceKernelWeight_le_output_profile J H Z A hZ hH)

/-- The corresponding source test obeys the same lattice-uniform bound
    with both input and output frequency sets unrestricted. -/
theorem norm_sq_periodicSourceTest_le_tsum_output_profile
    {scale : ℝ} (hscale : 0 < scale)
    (H : PeriodicSourceIndex → ℂ) (Z : WaveVector → ℝ) (A : ℝ)
    (hZ : Summable (fun k => frequencyMagnitude k * Z k ^ 2))
    (hH : ∀ z, ‖H z‖ ≤ A * frequencyMagnitude (z.1.1 + z.2.1) * Z (z.1.1 + z.2.1)) :
    ‖periodicSourceTest hscale H (summable_periodicSourceKernelWeight_of_output_profile H Z A hZ hH)‖ ^ 2 ≤
      360 * A ^ 2 * scale ^ 2 * ∑' k, frequencyMagnitude k * Z k ^ 2 := by
  rw [norm_sq_periodicSourceTest]
  have hsum := (summable_periodicSourceKernelWeight_of_output_profile H Z A hZ hH).tsum_le_of_sum_le
    (fun J => sum_periodicSourceKernelWeight_le_output_profile J H Z A hZ hH)
  calc
    _ ≤ scale ^ 2 * (360 * A ^ 2 * ∑' k, frequencyMagnitude k * Z k ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg scale)
    _ = _ := by ring

/-- The full-input source test for a selected advecting frequency set. -/
noncomputable def periodicSelectedConvectionTest
    {scale : ℝ} (hscale : 0 < scale) (S : Set WaveVector)
    (v : WaveVector → ComplexVelocity)
    (hv : Summable (fun k => frequencyMagnitude k * ‖v k‖ ^ 2)) :
    Lp ℂ 2 ((normalizedFrequencyMeasure scale).prod (normalizedFrequencyMeasure scale)) :=
  periodicSourceTest hscale (periodicSelectedConvectionKernel S v)
    (summable_periodicSourceKernelWeight_of_output_profile _ (fun k => ‖v k‖) 1 hv
      (norm_periodicSelectedConvectionKernel_le S v))

/-- The selected test has the same half-derivative bound independently of
    the selector and of the number of input or output frequencies. -/
theorem norm_sq_periodicSelectedConvectionTest_le
    {scale : ℝ} (hscale : 0 < scale) (S : Set WaveVector)
    (v : WaveVector → ComplexVelocity)
    (hv : Summable (fun k => frequencyMagnitude k * ‖v k‖ ^ 2)) :
    ‖periodicSelectedConvectionTest hscale S v hv‖ ^ 2 ≤
      360 * scale ^ 2 * ∑' k, frequencyMagnitude k * ‖v k‖ ^ 2 := by
  simpa only [periodicSelectedConvectionTest, one_pow, mul_one] using
    norm_sq_periodicSourceTest_le_tsum_output_profile hscale
      (periodicSelectedConvectionKernel S v) (fun k => ‖v k‖) 1 hv
      (norm_periodicSelectedConvectionKernel_le S v)

end NavierStokes
