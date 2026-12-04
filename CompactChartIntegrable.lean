import CompactChartTimeChange

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- A function continuous on a compact region and zero outside it is
    integrable, even if its formula is specified separately outside. -/
theorem integrable_of_compact_continuousOn_zero_off
    {K : Set V} (hK : IsCompact K) {f : V → ℝ}
    (hf : ContinuousOn f K) (hzero : ∀ y ∉ K, f y = 0) : Integrable f := by
  have hi : Integrable (K.indicator f) :=
    (hf.integrableOn_compact hK).integrable_indicator hK.isClosed.measurableSet
  have heq : K.indicator f = f := by
    funext y
    by_cases hy : y ∈ K
    · simp [hy]
    · simp [hy, hzero y hy]
  rw [heq] at hi
  exact hi

end NavierStokes
