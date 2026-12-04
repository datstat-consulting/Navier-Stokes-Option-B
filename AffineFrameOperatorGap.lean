import AffineFrameDiffusionGap

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 4000000 in
/-- A diffusion gap, skew transport, and a controlled remainder give the
    unprojected metric gap needed by the affine adjoint theorem. -/
theorem affineFrame_operator_metric_gap_of_components
    {K : Set V} {r E ν κ loss : ℝ} (A : V ≃L[ℝ] V)
    (hr : 0 ≤ r) (hE : 0 < E) (hframe : ‖A.toContinuousLinearMap‖ ≤ E) (hν : 0 ≤ ν)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : (κ + loss) * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2))
    (e : Space ≃L[ℝ] Space) (u d transport remainder : Packet) (hu : u ∈ packetFourierBand K)
    (hd : ∀ᵐ ξ ∂(volume : Measure V), (𝓕 d : Packet) ξ =
      ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ)
    (hskew : ⟪affineFramePacketMetric e u, affineFramePacketMetric e transport⟫_ℝ = 0)
    (hloss : -(loss * ‖affineFramePacketMetric e u‖ ^ 2) ≤
      ⟪affineFramePacketMetric e u, affineFramePacketMetric e remainder⟫_ℝ) :
    κ * ‖affineFramePacketMetric e u‖ ^ 2 ≤
      ⟪affineFramePacketMetric e u, affineFramePacketMetric e (d + transport + remainder)⟫_ℝ := by
  have hdiff := affineFrame_metric_diffusion_gap A hr hE hframe hν hbandRadius hbudget e u d hu hd
  rw [map_add, map_add, inner_add_right, inner_add_right, hskew, add_zero]
  linarith only [hdiff, hloss]

/-- A norm bound on the lower-order remainder supplies its signed work
    bound, leaving diffusion and skew transport to determine the gap. -/
theorem affineFrame_operator_metric_gap_of_remainder_norm
    {K : Set V} {r E ν κ loss : ℝ} (A : V ≃L[ℝ] V)
    (hr : 0 ≤ r) (hE : 0 < E) (hframe : ‖A.toContinuousLinearMap‖ ≤ E) (hν : 0 ≤ ν)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : (κ + loss) * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2))
    (e : Space ≃L[ℝ] Space) (u d transport remainder : Packet) (hu : u ∈ packetFourierBand K)
    (hd : ∀ᵐ ξ ∂(volume : Measure V), (𝓕 d : Packet) ξ =
      ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ)
    (hskew : ⟪affineFramePacketMetric e u, affineFramePacketMetric e transport⟫_ℝ = 0)
    (hrem : ‖affineFramePacketMetric e remainder‖ ≤ loss * ‖affineFramePacketMetric e u‖) :
    κ * ‖affineFramePacketMetric e u‖ ^ 2 ≤
      ⟪affineFramePacketMetric e u, affineFramePacketMetric e (d + transport + remainder)⟫_ℝ := by
  have hpair := abs_real_inner_le_norm (affineFramePacketMetric e u) (affineFramePacketMetric e remainder)
  have hnorm := mul_le_mul_of_nonneg_left hrem (norm_nonneg (affineFramePacketMetric e u))
  have hlow := neg_abs_le ⟪affineFramePacketMetric e u, affineFramePacketMetric e remainder⟫_ℝ
  have hloss : -(loss * ‖affineFramePacketMetric e u‖ ^ 2) ≤
      ⟪affineFramePacketMetric e u, affineFramePacketMetric e remainder⟫_ℝ := by
    nlinarith only [hpair, hnorm, hlow]
  exact affineFrame_operator_metric_gap_of_components A hr hE hframe hν hbandRadius hbudget
    e u d transport remainder hu hd hskew hloss

end NavierStokes
