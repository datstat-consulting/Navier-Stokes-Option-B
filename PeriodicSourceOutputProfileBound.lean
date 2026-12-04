import PeriodicFiniteSourceTest

open MeasureTheory Set

namespace NavierStokes

/-- A source kernel controlled by an output-frequency profile has a
    finite-test norm bounded by that profile's inverse half-derivative
    weight. The estimate does not depend on the input-list cardinality. -/
theorem norm_sq_finitePeriodicSourceTest_le_nonderivative_output_profile
    {scale A : ℝ} (hscale : 0 < scale) (J : Finset PeriodicSourceIndex) (O : Finset WaveVector)
    (hJ : ∀ z ∈ J, z.1.1 ≠ 0 ∧ z.2.1 ≠ 0) (hO : 0 ∉ O)
    (H : PeriodicSourceIndex → ℂ) (Z : WaveVector → ℝ)
    (houtput : ∀ z ∈ J, z.1.1 + z.2.1 ∈ O)
    (hH : ∀ z ∈ J, ‖H z‖ ≤ A * Z (z.1.1 + z.2.1)) :
    ‖finitePeriodicSourceTest scale J H‖ ^ 2 ≤
      360 * A ^ 2 * scale ^ 2 * ∑ k ∈ O, Z k ^ 2 / frequencyMagnitude k := by
  have hω (k : WaveVector) (hk : k ∈ O) : frequencyMagnitude k ≠ 0 := by
    have hk0 : k ≠ 0 := fun h => hO (h ▸ hk)
    exact (mul_pos (by positivity : 0 < 2 * Real.pi) (Real.sqrt_pos.mpr (waveLengthSq_pos hk0))).ne'
  have hprofile (z : PeriodicSourceIndex) (hz : z ∈ J) :
      ‖H z‖ ≤ A * frequencyMagnitude (z.1.1 + z.2.1) *
        (Z (z.1.1 + z.2.1) / frequencyMagnitude (z.1.1 + z.2.1)) := by
    have hzω := hω _ (houtput z hz)
    convert hH z hz using 1 <;> field_simp [hzω]
  have hbound := norm_sq_finitePeriodicSourceTest_le_output_profile hscale J O hJ hO H
    (fun k => Z k / frequencyMagnitude k) houtput hprofile
  refine hbound.trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  field_simp [hω k hk]
  <;> ring

end NavierStokes
