import AffineMetricDualLerayEnergy
import AffineMatrixBandCommutation

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- The band projection and affine Leray adjoint both disappear from
    dual-metric work against an annular solenoidal test. -/
theorem affineDualMetric_bandLeray_pairing {K : Set V} (hK : MeasurableSet K)
    (F : Space ≃L[ℝ] Space) (z v : Packet) (hzband : z ∈ packetFourierBand K)
    (hzsol : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z = z) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let H := affineFramePacketDualMetric F
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let G := affinePhysicalLeray (affineFrameInverseTranspose F)
    ⟪H z, H (P (L (G.adjoint v)))⟫_ℝ = ⟪H z, H v⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  intro P H L G
  let M := (affineFrameInverseTranspose F).symm.toContinuousLinearMap.adjoint
  have hH : H = affineMatrixLpLift M :=
    affinePointwiseOperator_adjoint (affineFrameInverseTranspose F).symm.toContinuousLinearMap
  have hHP (u : Packet) : H (P u) = P (H u) := by
    rw [hH]
    exact (packetFourierBand_projection_commutes hK M u).symm
  have hHzband : H z ∈ packetFourierBand K := by
    rw [hH]
    exact packetFourierBand_compLpL K M hzband
  have hPfix : P (H z) = H z := (Submodule.starProjection_eq_self_iff).2 hHzband
  have hPadj : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  rw [hHP]
  have hp := ContinuousLinearMap.adjoint_inner_right P (H z) (H (L (G.adjoint v)))
  rw [hPadj, hPfix] at hp
  exact hp.trans (affineDualMetric_leray_pairing F z v hzsol)

end NavierStokes
