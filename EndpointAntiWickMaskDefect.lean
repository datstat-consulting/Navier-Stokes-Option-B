import EndpointAntiWickOrComplement

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [MeasurableSpace X] {μ : Measure X}
local instance : IsScalarTower ℝ ℂ H := IsScalarTower.restrictScalars ℝ ℂ H
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ H :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ H).toInner

/-- An endpoint packet either detects the anti-Wick collar or forces a
    positive phase-space mask-defect mass. -/
theorem charged_endpoint_antiWick_or_maskDefect
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {mask : X → ℝ}
    (hmask : Measurable mask) (hbounded : ∀ x, |mask x| ≤ 1)
    (u φ : H) {δ : ℝ} (hδ : 0 ≤ δ) (hφ : ‖φ‖ ≤ 1)
    (hcharge : δ ≤ |⟪u, φ⟫_ℝ|) :
    ‖antiWick V mask hmask hbounded φ‖ ≤ 1 ∧
      (δ / 2 ≤ |⟪u, antiWick V mask hmask hbounded φ⟫_ℝ| ∨
        (δ / 2) ^ 2 ≤ ∫ x, (1 - mask x) ^ 2 * ‖V u x‖ ^ 2 ∂μ) := by
  obtain ⟨hφQ, hloc | hcomp⟩ := charged_endpoint_antiWick_or_complement V hmask hbounded u φ hφ hcharge
  · exact ⟨hφQ, Or.inl hloc⟩
  · refine ⟨hφQ, Or.inr ?_⟩
    have hsquare : (δ / 2) ^ 2 ≤ ‖u - antiWick V mask hmask hbounded u‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcomp 2
    have hdefect := norm_sq_antiWick_sub_apply_le V hmask (b := fun _ => 1) measurable_const
      hbounded (fun _ => by norm_num) u
    rw [antiWick_one] at hdefect
    exact hsquare.trans hdefect

end NavierStokes
