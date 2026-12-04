import AffineMetricCompleteLeakageBound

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

/-- One explicit constant controls the complete leakage when the state,
    coordinate, adjoint, coefficients, and involved operators share a cap. -/
theorem affineMetricProjected_complete_leakage_uniform_bound
    (P G S T C : Packet →L[ℝ] Packet) (u s w : Packet)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {R : ℝ} (hR : 1 ≤ R)
    (hP : ‖P‖ ≤ R) (hG : ‖G‖ ≤ R) (hS : ‖S‖ ≤ R)
    (hT : ∀ v : Packet, ‖T.adjoint v‖ ≤ R * ‖v‖) (hC : ‖C‖ ≤ R)
    (hu : ‖u‖ ≤ R) (hs : ‖s‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hρ : ∀ i x, |ρ i x| ≤ R) :
    |⟪S (u - G u), w⟫_ℝ + ⟪S (G (u - P u)), w⟫_ℝ -
        ⟪u - G u, T.adjoint w⟫_ℝ - ⟪G (u - P u), T.adjoint w⟫_ℝ -
        ⟪P (physicalBesselSchwartzDrift 1 le_rfl ρ (s - C (P u))), w⟫_ℝ| ≤
      (R * R + R * R) * ((R + R * R) + R * (R + R * R)) +
        (R * ((9 * (2 * Real.pi) * R) * (R + R * (R * R)))) * R := by
  have hR0 : 0 ≤ R := by linarith
  have hGu : ‖G u‖ ≤ R * R :=
    (G.le_opNorm u).trans (mul_le_mul hG hu (norm_nonneg _) hR0)
  have hPu : ‖P u‖ ≤ R * R :=
    (P.le_opNorm u).trans (mul_le_mul hP hu (norm_nonneg _) hR0)
  have hCPu : ‖C (P u)‖ ≤ R * (R * R) :=
    (C.le_opNorm (P u)).trans (mul_le_mul hC hPu (norm_nonneg _) hR0)
  have hTw : ‖T.adjoint w‖ ≤ R * R :=
    (hT w).trans (mul_le_mul_of_nonneg_left hw hR0)
  have hdefG : ‖u - G u‖ ≤ R + R * R := (norm_sub_le _ _).trans (add_le_add hu hGu)
  have hdefP : ‖u - P u‖ ≤ R + R * R := (norm_sub_le _ _).trans (add_le_add hu hPu)
  have hcoord : ‖s - C (P u)‖ ≤ R + R * (R * R) :=
    (norm_sub_le _ _).trans (add_le_add hs hCPu)
  have hA : ‖S‖ * ‖w‖ + ‖T.adjoint w‖ ≤ R * R + R * R :=
    add_le_add (mul_le_mul hS hw (norm_nonneg _) hR0) hTw
  have hB : ‖u - G u‖ + ‖G‖ * ‖u - P u‖ ≤ (R + R * R) + R * (R + R * R) :=
    add_le_add hdefG (mul_le_mul hG hdefP (norm_nonneg _) hR0)
  have hfirst : (‖S‖ * ‖w‖ + ‖T.adjoint w‖) * (‖u - G u‖ + ‖G‖ * ‖u - P u‖) ≤
      (R * R + R * R) * ((R + R * R) + R * (R + R * R)) := by
    exact mul_le_mul hA hB (by positivity) (by positivity)
  have hsecond : (‖P‖ * ((9 * (2 * Real.pi) * R) * ‖s - C (P u)‖)) * ‖w‖ ≤
      (R * ((9 * (2 * Real.pi) * R) * (R + R * (R * R)))) * R := by
    gcongr
  exact (affineMetricProjected_complete_leakage_bound P G S T C u s w ρ hR0 hρ).trans
    (add_le_add hfirst hsecond)

end NavierStokes
