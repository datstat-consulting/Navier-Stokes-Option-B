import AffineDualFrameStretch

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- The forward metric factor controls the inverse of the dual factor. -/
theorem affineFrame_dualMetric_norm_lower (F : Space ≃L[ℝ] Space) (u : Packet) :
    ‖u‖ ≤ ‖affineFramePacketMetric F‖ * ‖affineFramePacketDualMetric F u‖ := by
  let G := affineFramePacketMetric F
  let H := affineFramePacketDualMetric F
  have hpair : ‖u‖ ^ 2 ≤ ‖G u‖ * ‖H u‖ := by
    calc
      _ = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
      _ = ⟪G u, H u⟫_ℝ := (affineFrame_dualMetric_pairing F u u).symm
      _ ≤ _ := real_inner_le_norm _ _
  have hnorm : ‖G u‖ ≤ ‖G‖ * ‖u‖ := G.le_opNorm u
  have hbound : ‖u‖ * ‖u‖ ≤ ‖u‖ * (‖G‖ * ‖H u‖) := by
    have hmul := mul_le_mul_of_nonneg_right hnorm (norm_nonneg (H u))
    nlinarith [hpair, hmul]
  by_cases hz : ‖u‖ = 0
  · rw [hz]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · exact le_of_mul_le_mul_left hbound (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hz))

set_option maxHeartbeats 6000000 in
/-- Any bounded remainder has an explicit work bound in the dual metric. -/
theorem affineFrame_dualMetric_remainder_work
    (F : Space ≃L[ℝ] Space) (R : Packet →L[ℝ] Packet) (u : Packet) :
    -(‖affineFramePacketDualMetric F‖ * ‖R‖ * ‖affineFramePacketMetric F‖ *
      ‖affineFramePacketDualMetric F u‖ ^ 2) ≤
      ⟪affineFramePacketDualMetric F u, affineFramePacketDualMetric F (R u)⟫_ℝ := by
  let G := affineFramePacketMetric F
  let H := affineFramePacketDualMetric F
  have hu : ‖u‖ ≤ ‖G‖ * ‖H u‖ := affineFrame_dualMetric_norm_lower F u
  have hR : ‖R u‖ ≤ ‖R‖ * ‖u‖ := R.le_opNorm u
  have hH : ‖H (R u)‖ ≤ ‖H‖ * ‖R u‖ := H.le_opNorm (R u)
  have hbound : ‖H (R u)‖ ≤ (‖H‖ * ‖R‖ * ‖G‖) * ‖H u‖ := by
    calc
      _ ≤ ‖H‖ * ‖R u‖ := hH
      _ ≤ ‖H‖ * (‖R‖ * ‖u‖) := mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ ≤ ‖H‖ * (‖R‖ * (‖G‖ * ‖H u‖)) := by gcongr
      _ = _ := by ring
  have hpair := abs_real_inner_le_norm (H u) (H (R u))
  have hlower := neg_abs_le ⟪H u, H (R u)⟫_ℝ
  have hmul := mul_le_mul_of_nonneg_left hbound (norm_nonneg (H u))
  change -(‖H‖ * ‖R‖ * ‖G‖ * ‖H u‖ ^ 2) ≤ ⟪H u, H (R u)⟫_ℝ
  nlinarith only [hpair, hlower, hmul]

/-- A supplied operator-norm budget discharges the dual work hypothesis. -/
theorem affineFrame_dualMetric_remainder_work_of_budget
    (F : Space ≃L[ℝ] Space) (R : Packet →L[ℝ] Packet) {loss : ℝ}
    (hbudget : ‖affineFramePacketDualMetric F‖ * ‖R‖ * ‖affineFramePacketMetric F‖ ≤ loss)
    (u : Packet) :
    -(loss * ‖affineFramePacketDualMetric F u‖ ^ 2) ≤
      ⟪affineFramePacketDualMetric F u, affineFramePacketDualMetric F (R u)⟫_ℝ := by
  have hwork := affineFrame_dualMetric_remainder_work F R u
  have hmul := mul_le_mul_of_nonneg_right hbudget (sq_nonneg ‖affineFramePacketDualMetric F u‖)
  linarith only [hwork, hmul]

end NavierStokes
