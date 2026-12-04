import PeriodicUnboundedSourceProfile
import PeriodicFullSourceOutputSupport

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- An unselected first input has zero Fourier coefficient in the complete
    source test. -/
theorem periodicSelectedConvectionTest_repr_eq_zero_of_first_notMem
    (S : Set WaveVector) (v : WaveVector → ComplexVelocity)
    (hv : Summable (fun k => frequencyMagnitude k * ‖v k‖ ^ 2))
    (i : PeriodicSourceIndex) (hi : i.1.1 ∉ S) :
    physicalPeriodicSourceBasis.repr (periodicSelectedConvectionTest zero_lt_one S v hv) i = 0 := by
  unfold periodicSelectedConvectionTest
  apply periodicSourceTest_one_repr_eq_zero_of_kernel_zero
  simp [periodicSelectedConvectionKernel, hi]

/-- Choosing a lower frequency threshold gives exactly the support needed
    by the high-first-input source registry. -/
theorem periodicSelectedConvectionTest_repr_eq_zero_below
    (lower : ℝ) (v : WaveVector → ComplexVelocity)
    (hv : Summable (fun k => frequencyMagnitude k * ‖v k‖ ^ 2))
    (i : PeriodicSourceIndex) (hi : frequencyMagnitude i.1.1 < lower) :
    physicalPeriodicSourceBasis.repr
      (periodicSelectedConvectionTest zero_lt_one {k | lower ≤ frequencyMagnitude k} v hv) i = 0 :=
  periodicSelectedConvectionTest_repr_eq_zero_of_first_notMem _ v hv i (not_le_of_gt hi)

end NavierStokes
