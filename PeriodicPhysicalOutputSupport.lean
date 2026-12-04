import PeriodicFullSourceOutputSupport
import PeriodicCoreRestrictedPhysicalSource

open scoped Classical

namespace NavierStokes

/-- The full physical-time detector retains the output support of its
    underlying convection source test. -/
theorem periodicCoreFullPhysicalSourceTest_repr_eq_zero_of_output_notMem
    (O : Finset WaveVector) (hO : 0 ∉ O) (scale origin : ℝ)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) (i : PeriodicSourceIndex)
    (hi : i.1.1 + i.2.1 ∉ O) :
    physicalPeriodicSourceBasis.repr (periodicCoreFullPhysicalSourceTest O hO scale origin z t) i = 0 := by
  unfold periodicCoreFullPhysicalSourceTest
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply,
    periodicFullConvectionSourceTest_repr_eq_zero_of_output_notMem O hO _ i hi, smul_zero]

/-- Ordered input restrictions retain the same output support. -/
theorem periodicCoreRestrictedPhysicalSourceTest_repr_eq_zero_of_output_notMem
    (O : Finset WaveVector) (hO : 0 ∉ O) (S : Set PeriodicSourceIndex) (scale origin : ℝ)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) (i : PeriodicSourceIndex)
    (hi : i.1.1 + i.2.1 ∉ O) :
    physicalPeriodicSourceBasis.repr (periodicCoreRestrictedPhysicalSourceTest O hO S scale origin z t) i = 0 := by
  unfold periodicCoreRestrictedPhysicalSourceTest
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply,
    periodicRestrictedConvectionSourceTest_repr_eq_zero_of_output_notMem O hO _ S i hi, smul_zero]

end NavierStokes
