import PeriodicCoreRestrictedSource
import AnnularRecurrentOwnership

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Classical

namespace NavierStokes

/-- A zero kernel coefficient produces a zero physical Fourier
    coefficient in every finite source test. -/
theorem finitePeriodicSourceTest_one_repr_eq_zero_of_kernel_zero
    (J : Finset PeriodicSourceIndex) (H : PeriodicSourceIndex → ℂ) (i : PeriodicSourceIndex) (hi : H i = 0) :
    physicalPeriodicSourceBasis.repr (finitePeriodicSourceTest 1 J H) i = 0 := by
  classical
  rw [finitePeriodicSourceTest_one_eq_sum, map_sum, lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hij : i = j
  · subst j
    change physicalPeriodicSourceBasis.repr
      (((starRingEnd ℂ) (H i) / ((frequencyMagnitude i.1.1 : ℂ) * (frequencyMagnitude i.2.1 : ℂ))) •
        physicalPeriodicSourceBasis i) i = 0
    simp only [hi, map_zero, zero_div, zero_smul]
    rfl
  · simp [HilbertBasis.repr_self, lp.coeFn_single, hij]

/-- A zero kernel coefficient remains zero after taking the full source
    test limit. -/
theorem periodicSourceTest_one_repr_eq_zero_of_kernel_zero
    (H : PeriodicSourceIndex → ℂ) (hH : Summable (periodicSourceKernelWeight H))
    (i : PeriodicSourceIndex) (hi : H i = 0) :
    physicalPeriodicSourceBasis.repr (periodicSourceTest zero_lt_one H hH) i = 0 := by
  have hcont : Continuous (fun G : PhysicalPeriodicSource => physicalPeriodicSourceBasis.repr G i) := by
    simp_rw [HilbertBasis.repr_apply_apply]
    exact continuous_const.inner continuous_id
  have hlim := (hcont.tendsto (periodicSourceTest zero_lt_one H hH)).comp
    (tendsto_finitePeriodicSourceTest zero_lt_one H hH)
  have hzero : Tendsto (fun J : Finset PeriodicSourceIndex =>
      physicalPeriodicSourceBasis.repr (finitePeriodicSourceTest 1 J H) i) atTop (𝓝 0) := by
    simp_rw [finitePeriodicSourceTest_one_repr_eq_zero_of_kernel_zero _ H i hi]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hzero

/-- The unrestricted-input full-convection test only uses Fourier pairs
    whose sum lies in its prescribed output section. -/
theorem periodicFullConvectionSourceTest_repr_eq_zero_of_output_notMem
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity)
    (i : PeriodicSourceIndex) (hi : i.1.1 + i.2.1 ∉ O) :
    physicalPeriodicSourceBasis.repr (periodicFullConvectionSourceTest zero_lt_one O hO v) i = 0 := by
  unfold periodicFullConvectionSourceTest
  apply periodicSourceTest_one_repr_eq_zero_of_kernel_zero
  simp [fullConvectionSourceKernel, hi]

/-- The same output support holds for any ordered restriction of the
    input-frequency pairs. -/
theorem periodicRestrictedConvectionSourceTest_repr_eq_zero_of_output_notMem
    (O : Finset WaveVector) (hO : 0 ∉ O) (v : WaveVector → ComplexVelocity)
    (S : Set PeriodicSourceIndex) (i : PeriodicSourceIndex) (hi : i.1.1 + i.2.1 ∉ O) :
    physicalPeriodicSourceBasis.repr (periodicRestrictedConvectionSourceTest zero_lt_one O hO v S) i = 0 := by
  unfold periodicRestrictedConvectionSourceTest
  apply periodicSourceTest_one_repr_eq_zero_of_kernel_zero
  by_cases hS : i ∈ S <;> simp [restrictedConvectionSourceKernel, fullConvectionSourceKernel, hi, hS]

end NavierStokes
