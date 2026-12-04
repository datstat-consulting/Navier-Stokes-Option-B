import PeriodicCoreMixedConvection

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

/-- Retain an arbitrary set of ordered input pairs in the full convection
    source kernel. This includes pairs with an exterior frequency. -/
noncomputable def restrictedConvectionSourceKernel (O : Finset WaveVector)
    (v : WaveVector → ComplexVelocity) (S : Set PeriodicSourceIndex) : PeriodicSourceIndex → ℂ :=
  S.indicator (fullConvectionSourceKernel O v)

theorem sum_weight_restrictedConvectionSourceKernel_le (J : Finset PeriodicSourceIndex)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity)
    (S : Set PeriodicSourceIndex) :
    (∑ z ∈ J, periodicSourceKernelWeight (restrictedConvectionSourceKernel O v S) z) ≤
      360 * ∑ k ∈ O, frequencyMagnitude k * ‖v k‖ ^ 2 := by
  classical
  let J' := J.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ z ∈ S
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ J') : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 :=
    ⟨(Finset.mem_filter.mp hz).2.1, (Finset.mem_filter.mp hz).2.2.1⟩
  have h := norm_sq_finitePeriodicSourceTest_fullConvectionSourceKernel_le
    (scale := 1) (by norm_num) J' hJ O hO v
  rw [norm_sq_finitePeriodicSourceTest (by norm_num) J' hJ] at h
  have heq : (∑ z ∈ J, periodicSourceKernelWeight (restrictedConvectionSourceKernel O v S) z) =
      ∑ z ∈ J', periodicSourceKernelWeight (fullConvectionSourceKernel O v) z := by
    rw [show J' = _ from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hm : z.1.1 = 0 <;> by_cases hn : z.2.1 = 0 <;> by_cases hz : z ∈ S <;>
      simp [periodicSourceKernelWeight, restrictedConvectionSourceKernel, hm, hn, hz, frequencyMagnitude]
  rw [heq]
  simpa only [periodicSourceKernelWeight, one_pow, one_mul, mul_one] using h

theorem summable_weight_restrictedConvectionSourceKernel (O : Finset WaveVector) (hO : 0 ∉ O)
    (v : WaveVector → ComplexVelocity) (S : Set PeriodicSourceIndex) :
    Summable (periodicSourceKernelWeight (restrictedConvectionSourceKernel O v S)) :=
  summable_of_sum_le (fun z => by unfold periodicSourceKernelWeight; positivity)
    fun J => sum_weight_restrictedConvectionSourceKernel_le J O hO v S

/-- The full normalized source test restricted to an ordered input set. -/
noncomputable def periodicRestrictedConvectionSourceTest {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity)
    (S : Set PeriodicSourceIndex) :
    Lp ℂ 2 ((normalizedFrequencyMeasure scale).prod (normalizedFrequencyMeasure scale)) :=
  periodicSourceTest hscale (restrictedConvectionSourceKernel O v S)
    (summable_weight_restrictedConvectionSourceKernel O hO v S)

theorem norm_sq_periodicRestrictedConvectionSourceTest_le {scale : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity)
    (S : Set PeriodicSourceIndex) :
    ‖periodicRestrictedConvectionSourceTest hscale O hO v S‖ ^ 2 ≤
      360 * scale ^ 2 * ∑ k ∈ O, frequencyMagnitude k * ‖v k‖ ^ 2 := by
  rw [periodicRestrictedConvectionSourceTest, norm_sq_periodicSourceTest]
  exact (mul_le_mul_of_nonneg_left ((summable_weight_restrictedConvectionSourceKernel O hO v S).tsum_le_of_sum_le
    (fun J => sum_weight_restrictedConvectionSourceKernel_le J O hO v S)) (sq_nonneg _)).trans_eq (by ring)

end NavierStokes
