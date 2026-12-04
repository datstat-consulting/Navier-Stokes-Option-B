import EndpointLocalizedOrComplement
import AntiWick

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [MeasurableSpace X] {μ : Measure X}
local instance : IsScalarTower ℝ ℂ H := IsScalarTower.restrictScalars ℝ ℂ H
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ H :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ H).toInner

/-- A charged endpoint packet either has a charged anti-Wick localization
    or the complementary state has a quantitative L² norm. -/
theorem charged_endpoint_antiWick_or_complement
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {mask : X → ℝ}
    (hmask : Measurable mask) (hbounded : ∀ x, |mask x| ≤ 1)
    (u φ : H) {δ : ℝ} (hφ : ‖φ‖ ≤ 1) (hcharge : δ ≤ |⟪u, φ⟫_ℝ|) :
    ‖antiWick V mask hmask hbounded φ‖ ≤ 1 ∧
      (δ / 2 ≤ |⟪u, antiWick V mask hmask hbounded φ⟫_ℝ| ∨
        δ / 2 ≤ ‖u - antiWick V mask hmask hbounded u‖) := by
  let Q : H →L[ℝ] H := (antiWick V mask hmask hbounded).restrictScalars ℝ
  have hself : Q.adjoint = Q := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    change (⟪antiWick V mask hmask hbounded w, v⟫_ℂ).re =
      (⟪w, antiWick V mask hmask hbounded v⟫_ℂ).re
    have h := ContinuousLinearMap.adjoint_inner_right (antiWick V mask hmask hbounded) w v
    rw [antiWick_adjoint_eq] at h
    exact congrArg Complex.re h.symm
  have hQ : ‖Q‖ ≤ 1 := by
    change ‖(antiWick V mask hmask hbounded).restrictScalars ℝ‖ ≤ 1
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_antiWick_le_one V hmask hbounded
  exact charged_endpoint_localized_or_complement Q hself hQ u φ hφ hcharge

end NavierStokes
