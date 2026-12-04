import AffineDualFrameStretch
import HilbertBackwardSubspace
import HilbertProjectedMetricPairing

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- The backward adjoint stays in the invariant band and decays in the
    dual metric, with no gap imposed on the ambient Galerkin padding. -/
theorem exists_affineFrame_dualBand_adjoint_decay
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (W : Submodule ℝ Packet) [W.HasOrthogonalProjection]
    (Q : Packet →L[ℝ] Packet) (hQadj : Q.adjoint = Q) (hQidem : ∀ x, Q (Q x) = Q x)
    (hQW : ∀ x ∈ W, Q x ∈ W)
    (hQmatrix : ∀ (M : MatrixMap) x, Q (M.compLpL 2 volume x) = M.compLpL 2 volume (Q x))
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b)) (padding : ℝ)
    (hAW : ∀ t ∈ Icc a b, ∀ x ∈ W, (A t).adjoint x ∈ W)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) (F' t) (Icc a b) t)
    (hgap : ∀ t ∈ Icc a b, ∀ x ∈ W, Q x = x →
      κ * ‖affineFramePacketDualMetric (F t) x‖ ^ 2 ≤
        ⟪affineFramePacketDualMetric (F t) x,
          affineFramePacketDualMetric (F t) ((A t).adjoint x +
            (affineFramePacketStretch (F t) (F' t)).adjoint x)⟫_ℝ)
    (φ : Packet) (hφW : φ ∈ W) (hφQ : Q φ = φ) :
    ∃ z : ℝ → Packet, z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z
        ((hilbertPaddedGalerkinOperator Q (A t) padding).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, z t ∈ W) ∧ (∀ t ∈ Icc a b, Q (z t) = z t) ∧
      (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
        Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) ∧
      (∫ t in a..b, ‖affineFramePacketDualMetric (F t) (z t)‖ ^ 2) ≤
        ‖affineFramePacketDualMetric (F b) φ‖ ^ 2 / (2 * κ) := by
  let B (t : ℝ) := hilbertPaddedGalerkinOperator Q (A t) padding
  have hB : ContinuousOn B (Icc a b) :=
    (continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)).add continuousOn_const
  have hBW (t : ℝ) (ht : t ∈ Icc a b) (x : Packet) (hx : x ∈ W) : (B t).adjoint x ∈ W :=
    hilbertPaddedGalerkinOperator_adjoint_mem W Q (A t) padding hQadj hQW (hAW t ht) hx
  obtain ⟨z, hzterm, hz, hzQ⟩ :=
    exists_backward_padded_hilbert_adjoint hab Q hQadj hQidem A hA padding φ hφQ
  have hzW := hilbert_backward_adjoint_mem_subspace hab W B hB hBW z φ hφW hzterm hz
  let G (t : ℝ) := affineFramePacketDualMetric (F t)
  let G' (t : ℝ) := affineFramePacketDualMetricDerivative (F' t)
  let S (t : ℝ) := -(affineFramePacketStretch (F t) (F' t)).adjoint
  let f (t : ℝ) := (B t).adjoint (z t) - S t (z t)
  have hG (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt G (G' t) (Icc a b) t :=
    (affineFramePacketDualMetric_hasDerivWithinAt (hF t ht)).1
  have hz' (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt z (S t (z t) + f t) (Icc a b) t := by
    convert hz t ht using 1 <;> dsimp only [f] <;> abel
  have hcancel (t : ℝ) (ht : t ∈ Icc a b) : G' t (z t) + G t (S t (z t)) = 0 := by
    simpa only [S, ContinuousLinearMap.neg_apply] using
      (affineFramePacketDualMetric_hasDerivWithinAt (hF t ht)).2 (z t)
  have hQG (t : ℝ) (x : Packet) : Q (G t x) = G t (Q x) := by
    let M := (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap
    have hM : G t = affineMatrixLpLift M.adjoint := affinePointwiseOperator_adjoint M
    rw [hM]
    exact hQmatrix M.adjoint x
  have hQS (t : ℝ) (x : Packet) (hx : Q x = x) : Q (S t x) = S t x := by
    let M := complexAffineOperator ((spatialTranspose (F' t)).comp
      (spatialTranspose (F t).symm.toContinuousLinearMap))
    have hM : (affineFramePacketStretch (F t) (F' t)).adjoint = affineMatrixLpLift M.adjoint :=
      affinePointwiseOperator_adjoint M
    change Q (-((affineFramePacketStretch (F t) (F' t)).adjoint x)) =
      -((affineFramePacketStretch (F t) (F' t)).adjoint x)
    rw [hM, map_neg]
    change -Q (M.adjoint.compLpL 2 volume x) = -(M.adjoint.compLpL 2 volume x)
    rw [hQmatrix M.adjoint x, hx]
  have hgap' (t : ℝ) (ht : t ∈ Icc a b) :
      κ * ‖G t (z t)‖ ^ 2 ≤ ⟪G t (z t), G t (f t)⟫_ℝ := by
    have hpair := projected_metric_pairing_eq Q (A t) (G t) (S t) padding hQadj
      (hQG t) (z t) (hzQ t ht) (hQS t (z t) (hzQ t ht))
    change κ * ‖G t (z t)‖ ^ 2 ≤ ⟪G t (z t),
      G t ((hilbertPaddedGalerkinOperator Q (A t) padding).adjoint (z t) - S t (z t))⟫_ℝ
    have hg := hgap t ht (z t) (hzW t ht) (hzQ t ht)
    have hg' : κ * ‖G t (z t)‖ ^ 2 ≤ ⟪G t (z t),
        G t ((A t).adjoint (z t) - S t (z t))⟫_ℝ := by
      simpa only [S, ContinuousLinearMap.neg_apply, sub_neg_eq_add] using hg
    exact hpair.symm ▸ hg'
  obtain ⟨hdecay, hsquare⟩ := movingMetric_backward_decay_and_square hab hκ G G' S z f hG hz' hcancel hgap'
  refine ⟨z, hzterm, hz, hzW, hzQ, ?_, ?_⟩
  · simpa only [hzterm] using hdecay
  · simpa only [hzterm] using hsquare

end NavierStokes
