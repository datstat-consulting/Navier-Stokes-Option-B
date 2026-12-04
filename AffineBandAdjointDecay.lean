import AffineFrameAdjointDecay
import HilbertBackwardSubspace
import HilbertProjectedMetricPairing

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 5000000 in
/-- The affine adjoint stays in the band and decays when its metric gap
    holds on the band; the ambient padding needs no gap estimate. -/
theorem exists_affineFrame_band_adjoint_decay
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
      κ * ‖affineFramePacketMetric (F t) x‖ ^ 2 ≤
        ⟪affineFramePacketMetric (F t) x,
          affineFramePacketMetric (F t) ((A t).adjoint x - affineFramePacketStretch (F t) (F' t) x)⟫_ℝ)
    (φ : Packet) (hφW : φ ∈ W) (hφQ : Q φ = φ) :
    ∃ z : ℝ → Packet, z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z
        ((hilbertPaddedGalerkinOperator Q (A t) padding).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, z t ∈ W) ∧ (∀ t ∈ Icc a b, Q (z t) = z t) ∧
      (∀ t ∈ Icc a b, ‖affineFramePacketMetric (F t) (z t)‖ ≤
        Real.exp (-κ * (b - t)) * ‖affineFramePacketMetric (F b) φ‖) ∧
      (∫ t in a..b, ‖affineFramePacketMetric (F t) (z t)‖ ^ 2) ≤
        ‖affineFramePacketMetric (F b) φ‖ ^ 2 / (2 * κ) := by
  let B (t : ℝ) := hilbertPaddedGalerkinOperator Q (A t) padding
  have hB : ContinuousOn B (Icc a b) :=
    (continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)).add continuousOn_const
  have hBW (t : ℝ) (ht : t ∈ Icc a b) (x : Packet) (hx : x ∈ W) : (B t).adjoint x ∈ W :=
    hilbertPaddedGalerkinOperator_adjoint_mem W Q (A t) padding hQadj hQW (hAW t ht) hx
  obtain ⟨z, hzterm, hz, hzQ⟩ :=
    exists_backward_padded_hilbert_adjoint hab Q hQadj hQidem A hA padding φ hφQ
  have hzW := hilbert_backward_adjoint_mem_subspace hab W B hB hBW z φ hφW hzterm hz
  let G (t : ℝ) := affineFramePacketMetric (F t)
  let G' (t : ℝ) := affineFramePacketMetricDerivative (F t) (F' t)
  let S (t : ℝ) := affineFramePacketStretch (F t) (F' t)
  let f (t : ℝ) := (B t).adjoint (z t) - S t (z t)
  have hG (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt G (G' t) (Icc a b) t :=
    (affineFramePacketMetric_hasDerivWithinAt (hF t ht)).1
  have hz' (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt z (S t (z t) + f t) (Icc a b) t := by
    convert hz t ht using 1 <;> dsimp only [f] <;> abel
  have hcancel (t : ℝ) (ht : t ∈ Icc a b) : G' t (z t) + G t (S t (z t)) = 0 :=
    (affineFramePacketMetric_hasDerivWithinAt (hF t ht)).2 (z t)
  have hQG (t : ℝ) (x : Packet) : Q (G t x) = G t (Q x) :=
    hQmatrix (affineFrameInverseTranspose (F t)).toContinuousLinearMap x
  have hQS (t : ℝ) (x : Packet) (hx : Q x = x) : Q (S t x) = S t x := by
    change Q ((complexAffineOperator ((spatialTranspose (F' t)).comp
      (spatialTranspose (F t).symm.toContinuousLinearMap))).compLpL 2 volume x) = S t x
    rw [hQmatrix, hx]
    rfl
  have hgap' (t : ℝ) (ht : t ∈ Icc a b) :
      κ * ‖G t (z t)‖ ^ 2 ≤ ⟪G t (z t), G t (f t)⟫_ℝ := by
    have hpair := projected_metric_pairing_eq Q (A t) (G t) (S t) padding hQadj
      (hQG t) (z t) (hzQ t ht) (hQS t (z t) (hzQ t ht))
    change κ * ‖G t (z t)‖ ^ 2 ≤ ⟪G t (z t),
      G t ((hilbertPaddedGalerkinOperator Q (A t) padding).adjoint (z t) - S t (z t))⟫_ℝ
    exact hpair.symm ▸ (hgap t ht (z t) (hzW t ht) (hzQ t ht))
  obtain ⟨hdecay, hsquare⟩ := movingMetric_backward_decay_and_square hab hκ G G' S z f hG hz' hcancel hgap'
  refine ⟨z, hzterm, hz, hzW, hzQ, ?_, ?_⟩
  · simpa only [hzterm] using hdecay
  · simpa only [hzterm] using hsquare

end NavierStokes
