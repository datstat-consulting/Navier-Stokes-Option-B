import PeriodicAffineHighKernelSupport

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- Any finite bundle of affine derivative components retains the common
    first-input frequency threshold. -/
theorem affineHighDerivativeKernel_bundle_repr_eq_zero_below
    (scale lower : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (Ψ : Space → Space)
    (I : Finset (Fin 3 × Fin 3))
    (hkernel : ∀ j i, Summable (periodicSourceKernelWeight
      (affineHighDerivativeKernel scale e center Ψ {n | lower ≤ frequencyMagnitude n} j i)))
    (z : PeriodicSourceIndex) (hz : frequencyMagnitude z.1.1 < lower) :
    physicalPeriodicSourceBasis.repr
      (∑ q ∈ I, periodicSourceTest zero_lt_one
        (affineHighDerivativeKernel scale e center Ψ {n | lower ≤ frequencyMagnitude n} q.1 q.2)
        (hkernel q.1 q.2)) z = 0 := by
  rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro q hq
  exact affineHighDerivativeKernel_source_repr_eq_zero_below scale lower e center Ψ q.1 q.2 (hkernel q.1 q.2) z hz

end NavierStokes
