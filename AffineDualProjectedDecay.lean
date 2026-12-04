import AffineDualFrameStretch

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
private theorem dualMetric_eq_matrixLift (F : Space ≃L[ℝ] Space) :
    affineFramePacketDualMetric F =
      affineMatrixLpLift (affineFrameInverseTranspose F).symm.toContinuousLinearMap.adjoint := by
  exact affinePointwiseOperator_adjoint (affineFrameInverseTranspose F).symm.toContinuousLinearMap

set_option maxHeartbeats 6000000 in
private theorem stretchAdjoint_eq_matrixLift (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space) :
    (affineFramePacketStretch F F').adjoint =
      affineMatrixLpLift (complexAffineOperator ((spatialTranspose F').comp
        (spatialTranspose F.symm.toContinuousLinearMap))).adjoint := by
  exact affinePointwiseOperator_adjoint
    (complexAffineOperator ((spatialTranspose F').comp (spatialTranspose F.symm.toContinuousLinearMap)))

set_option maxHeartbeats 6000000 in
/-- A Galerkin adjoint with the physical opposite-adjoint stretch has
    backward decay in the dual affine metric whenever the remaining
    diffusion and transport terms satisfy the displayed gap. -/
theorem exists_affineFrame_dual_projected_adjoint_decay
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (Q : Packet →L[ℝ] Packet) (hQadj : Q.adjoint = Q) (hQidem : ∀ x, Q (Q x) = Q x)
    (hQmatrix : ∀ (M : MatrixMap) x, Q (M.compLpL 2 volume x) = M.compLpL 2 volume (Q x))
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b)) (padding : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) (F' t) (Icc a b) t)
    (hgap : ∀ t ∈ Icc a b, ∀ x, Q x = x →
      κ * ‖affineFramePacketDualMetric (F t) x‖ ^ 2 ≤
        ⟪affineFramePacketDualMetric (F t) x,
          affineFramePacketDualMetric (F t) ((A t).adjoint x +
            (affineFramePacketStretch (F t) (F' t)).adjoint x)⟫_ℝ)
    (φ : Packet) (hφ : Q φ = φ) :
    ∃ z : ℝ → Packet, z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z
        ((hilbertPaddedGalerkinOperator Q (A t) padding).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, Q (z t) = z t) ∧
      (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
        Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) ∧
      (∫ t in a..b, ‖affineFramePacketDualMetric (F t) (z t)‖ ^ 2) ≤
        ‖affineFramePacketDualMetric (F b) φ‖ ^ 2 / (2 * κ) := by
  let G (t : ℝ) := affineFramePacketDualMetric (F t)
  let G' (t : ℝ) := affineFramePacketDualMetricDerivative (F' t)
  let S (t : ℝ) := -(affineFramePacketStretch (F t) (F' t)).adjoint
  have hG (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt G (G' t) (Icc a b) t :=
    (affineFramePacketDualMetric_hasDerivWithinAt (hF t ht)).1
  have hcancel (t : ℝ) (ht : t ∈ Icc a b) (x : Packet) (_hx : Q x = x) :
      G' t x + G t (S t x) = 0 := by
    simpa only [ContinuousLinearMap.neg_apply] using (affineFramePacketDualMetric_hasDerivWithinAt (hF t ht)).2 x
  have hQG (t : ℝ) (_ht : t ∈ Icc a b) (x : Packet) : Q (G t x) = G t (Q x) := by
    change Q (affineFramePacketDualMetric (F t) x) = affineFramePacketDualMetric (F t) (Q x)
    rw [dualMetric_eq_matrixLift]
    exact hQmatrix (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap.adjoint x
  have hS (t : ℝ) (_ht : t ∈ Icc a b) (x : Packet) (hx : Q x = x) : Q (S t x) = S t x := by
    change Q (-((affineFramePacketStretch (F t) (F' t)).adjoint x)) =
      -((affineFramePacketStretch (F t) (F' t)).adjoint x)
    rw [stretchAdjoint_eq_matrixLift, map_neg]
    let M := (complexAffineOperator ((spatialTranspose (F' t)).comp
      (spatialTranspose (F t).symm.toContinuousLinearMap))).adjoint
    change -Q (M.compLpL 2 volume x) = -(M.compLpL 2 volume x)
    rw [hQmatrix M x, hx]
  have hgap' (t : ℝ) (ht : t ∈ Icc a b) (x : Packet) (hx : Q x = x) :
      κ * ‖G t x‖ ^ 2 ≤ ⟪G t x, G t ((A t).adjoint x - S t x)⟫_ℝ := by
    simpa only [S, ContinuousLinearMap.neg_apply, sub_neg_eq_add] using hgap t ht x hx
  exact exists_backward_padded_adjoint_of_unprojected_metric_gap hab hκ Q hQadj hQidem
    A hA padding G G' S hG hcancel hQG hS hgap' φ hφ

end NavierStokes
