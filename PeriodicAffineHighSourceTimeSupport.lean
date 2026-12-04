import PeriodicAffineIntegratedSourceBound
import PeriodicHighFirstInputSourceRegistry

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- Pulling a source test back to physical time preserves a first-input
    frequency threshold. -/
theorem physicalTime_source_preserves_firstInput_support
    {duration origin t lower : ℝ} (scale : ℝˣ) (ht : t ∈ Icc 0 duration)
    (g : ℝ → PhysicalPeriodicSource)
    (hsupport : ∀ τ ∈ Icc 0 duration, ∀ m : PeriodicSourceIndex,
      frequencyMagnitude m.1.1 < lower → physicalPeriodicSourceBasis.repr (g τ) m = 0) :
    ∀ q ∈ Ioc origin (physicalTime scale origin t), ∀ m : PeriodicSourceIndex,
      frequencyMagnitude m.1.1 < lower →
      physicalPeriodicSourceBasis.repr
        ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q)) m = 0 := by
  intro q hq m hm
  let a : ℝ := scale
  let finish := physicalTime scale origin t
  let τ := normalizedTime a origin q
  have hnormFinish : normalizedTime a origin finish = t := by
    dsimp only [finish, normalizedTime, physicalTime, a]
    field_simp [scale.ne_zero]
    <;> ring
  have hτ : τ ∈ Icc 0 duration := by
    constructor
    · dsimp only [τ, normalizedTime]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq.1.le)
    · exact ((normalizedTime_monotone a origin hq.2).trans_eq hnormFinish).trans ht.2
  have hzero : physicalPeriodicSourceBasis.repr (g (normalizedTime scale origin q)) m = 0 := by
    change physicalPeriodicSourceBasis.repr (g τ) m = 0
    exact hsupport τ hτ m hm
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hzero, mul_zero]

end NavierStokes
