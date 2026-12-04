import PeriodicAffineHighKernelBundleGeneral

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- Equal chart tests produce the same finite source bundle. -/
theorem affineHighKernelBundle_congr_test
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (S : Set WaveVector)
    {θ θ' : Space → Space} (heq : θ = θ')
    (hk : ∀ j i, Summable (periodicSourceKernelWeight (affineHighDerivativeKernel scale e center θ S j i))) :
    ∃ hk' : ∀ j i, Summable (periodicSourceKernelWeight (affineHighDerivativeKernel scale e center θ' S j i)),
      (∑ q : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
        (affineHighDerivativeKernel scale e center θ S q.1 q.2) (hk q.1 q.2)) =
      ∑ q : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
        (affineHighDerivativeKernel scale e center θ' S q.1 q.2) (hk' q.1 q.2) := by
  subst θ'
  exact ⟨hk, rfl⟩

end NavierStokes
