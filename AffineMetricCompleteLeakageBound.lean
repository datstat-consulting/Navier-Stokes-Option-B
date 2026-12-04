import AffineMetricLeakageBound
import AffineBandGeneratorBounds

open MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- Bound all five terms of the affine metric leakage, including the
    Bessel-coordinate drift omitted from the four-term projection bound. -/
theorem affineMetricProjected_complete_leakage_bound
    (P G S T C : Packet →L[ℝ] Packet) (u s w : Packet)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {D : ℝ} (hD : 0 ≤ D)
    (hρ : ∀ i x, |ρ i x| ≤ D) :
    |⟪S (u - G u), w⟫_ℝ + ⟪S (G (u - P u)), w⟫_ℝ -
        ⟪u - G u, T.adjoint w⟫_ℝ - ⟪G (u - P u), T.adjoint w⟫_ℝ -
        ⟪P (physicalBesselSchwartzDrift 1 le_rfl ρ (s - C (P u))), w⟫_ℝ| ≤
      (‖S‖ * ‖w‖ + ‖T.adjoint w‖) * (‖u - G u‖ + ‖G‖ * ‖u - P u‖) +
        (‖P‖ * ((9 * (2 * Real.pi) * D) * ‖s - C (P u)‖)) * ‖w‖ := by
  let v := physicalBesselSchwartzDrift 1 le_rfl ρ (s - C (P u))
  have hv : ‖v‖ ≤ (9 * (2 * Real.pi) * D) * ‖s - C (P u)‖ :=
    norm_physicalBesselSchwartzDrift_le_of_bound ρ hD hρ _
  have hterm : |⟪P v, w⟫_ℝ| ≤
      (‖P‖ * ((9 * (2 * Real.pi) * D) * ‖s - C (P u)‖)) * ‖w‖ := by
    calc
      _ ≤ ‖P v‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖P‖ * ‖v‖) * ‖w‖ := mul_le_mul_of_nonneg_right (P.le_opNorm v) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (norm_nonneg P)) (norm_nonneg _)
  have hhead := affineMetricProjected_leakage_bound P G S T u w
  exact (abs_sub _ _).trans (add_le_add hhead hterm)

end NavierStokes
