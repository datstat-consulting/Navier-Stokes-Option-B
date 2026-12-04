import AffineAnnularMetricGalerkin
import HilbertProjectedMetricPairing

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 5000000 in
/-- Compressing a bounded operator to the annulus supplies band invariance
    without assuming that the original operator preserves the band. Its
    metric work on the band is unchanged. -/
theorem affine_annularCompression_preserves_metric_gap
    {K : Set V} (hK : IsCompact K) {a b κ : ℝ}
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b))
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hgap : ∀ t ∈ Icc a b, ∀ x ∈ packetFourierBand K,
      κ * ‖affineFramePacketMetric (F t) x‖ ^ 2 ≤
        ⟪affineFramePacketMetric (F t) x,
          affineFramePacketMetric (F t) ((A t).adjoint x -
            affineFramePacketStretch (F t) (F' t) x)⟫_ℝ) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let B (t : ℝ) := hilbertPaddedGalerkinOperator P (A t) 0
    ContinuousOn B (Icc a b) ∧
    (∀ t ∈ Icc a b, ∀ x ∈ packetFourierBand K, (B t).adjoint x ∈ packetFourierBand K) ∧
    ∀ t ∈ Icc a b, ∀ x ∈ packetFourierBand K,
      κ * ‖affineFramePacketMetric (F t) x‖ ^ 2 ≤
        ⟪affineFramePacketMetric (F t) x,
          affineFramePacketMetric (F t) ((B t).adjoint x -
            affineFramePacketStretch (F t) (F' t) x)⟫_ℝ := by
  let W := packetFourierBand K
  letI : CompleteSpace W := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := W.starProjection
  let B (t : ℝ) := hilbertPaddedGalerkinOperator P (A t) 0
  have hPadj : P.adjoint = P := W.starProjection_isSymmetric.clm_adjoint_eq
  have hPfix (x : Packet) (hx : x ∈ W) : P x = x :=
    (Submodule.starProjection_eq_self_iff).2 hx
  refine ⟨(continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)).add continuousOn_const, ?_, ?_⟩
  · intro t ht x hx
    rw [hilbertPaddedGalerkinOperator_adjoint_apply P (A t) 0 hPadj x]
    exact W.add_mem (W.starProjection_apply_mem _)
      (W.smul_mem 0 (W.sub_mem hx (W.starProjection_apply_mem x)))
  · intro t ht x hx
    have hPF (y : Packet) : P (affineFramePacketMetric (F t) y) =
        affineFramePacketMetric (F t) (P y) :=
      packetFourierBand_projection_commutes hK.isClosed.measurableSet
        (affineFrameInverseTranspose (F t)).toContinuousLinearMap y
    have hPS : P (affineFramePacketStretch (F t) (F' t) x) =
        affineFramePacketStretch (F t) (F' t) x := by
      change P ((complexAffineOperator ((spatialTranspose (F' t)).comp
        (spatialTranspose (F t).symm.toContinuousLinearMap))).compLpL 2 volume x) = _
      rw [packetFourierBand_projection_commutes hK.isClosed.measurableSet, hPfix x hx]
      rfl
    have heq := projected_metric_pairing_eq P (A t) (affineFramePacketMetric (F t))
      (affineFramePacketStretch (F t) (F' t)) 0 hPadj hPF x (hPfix x hx) hPS
    exact heq.symm ▸ hgap t ht x hx

end NavierStokes
