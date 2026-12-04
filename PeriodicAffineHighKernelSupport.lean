import PeriodicAffineHighDerivativeKernel
import PeriodicFullSourceOutputSupport

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- The affine derivative kernel has no source coefficient outside
    the selected first-input frequencies. -/
theorem affineHighDerivativeKernel_source_repr_eq_zero_of_first_notMem
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (Ψ : Space → Space)
    (S : Set WaveVector) (j i : Fin 3)
    (hkernel : Summable (periodicSourceKernelWeight (affineHighDerivativeKernel scale e center Ψ S j i)))
    (z : PeriodicSourceIndex) (hz : z.1.1 ∉ S) :
    physicalPeriodicSourceBasis.repr
      (periodicSourceTest zero_lt_one (affineHighDerivativeKernel scale e center Ψ S j i) hkernel) z = 0 := by
  apply periodicSourceTest_one_repr_eq_zero_of_kernel_zero
  simp [affineHighDerivativeKernel, hz]

/-- The frequency threshold gives the exact support required by the
    high-first-input stopping registry. -/
theorem affineHighDerivativeKernel_source_repr_eq_zero_below
    (scale lower : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (Ψ : Space → Space)
    (j i : Fin 3)
    (hkernel : Summable (periodicSourceKernelWeight
      (affineHighDerivativeKernel scale e center Ψ {n | lower ≤ frequencyMagnitude n} j i)))
    (z : PeriodicSourceIndex) (hz : frequencyMagnitude z.1.1 < lower) :
    physicalPeriodicSourceBasis.repr
      (periodicSourceTest zero_lt_one
        (affineHighDerivativeKernel scale e center Ψ {n | lower ≤ frequencyMagnitude n} j i) hkernel) z = 0 :=
  affineHighDerivativeKernel_source_repr_eq_zero_of_first_notMem scale e center Ψ _ j i hkernel z (not_le_of_gt hz)

end NavierStokes
