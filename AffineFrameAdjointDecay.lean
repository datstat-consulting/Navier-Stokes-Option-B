import AffinePhysicalStretchCancellation
import HilbertMetricCommutationAdjoint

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

/-- The inverse-transpose affine frame acting on packet one-forms. -/
noncomputable def affineFramePacketMetric (e : Space ≃L[ℝ] Space) : Packet →L[ℝ] Packet :=
  affineMatrixLpLift (affineFrameInverseTranspose e).toContinuousLinearMap

/-- The time derivative of the inverse-transpose frame factor. -/
noncomputable def affineFramePacketMetricDerivative (e : Space ≃L[ℝ] Space)
    (e' : Space →L[ℝ] Space) : Packet →L[ℝ] Packet :=
  affineMatrixLpLift (complexAffineOperator (spatialTranspose
    (-(e.symm.toContinuousLinearMap.comp (e'.comp e.symm.toContinuousLinearMap)))))

/-- The one-form stretch in the affine momentum equation. -/
noncomputable def affineFramePacketStretch (e : Space ≃L[ℝ] Space)
    (e' : Space →L[ℝ] Space) : Packet →L[ℝ] Packet :=
  affineMatrixLpLift (complexAffineOperator
    ((spatialTranspose e').comp (spatialTranspose e.symm.toContinuousLinearMap)))

/-- The paper's frame derivative and one-form stretch cancel on packets. -/
theorem affineFramePacketMetric_hasDerivWithinAt {J : Set ℝ} {t : ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J t) :
    HasDerivWithinAt (fun s => affineFramePacketMetric (F s))
        (affineFramePacketMetricDerivative (F t) F') J t ∧
      ∀ u : Packet, affineFramePacketMetricDerivative (F t) F' u +
        affineFramePacketMetric (F t) (affineFramePacketStretch (F t) F' u) = 0 := by
  refine ⟨(affineFrame_metric_factor_derivative hF).1, ?_⟩
  exact affineFrame_physical_stretch_cancellation (F t) F'

set_option maxHeartbeats 4000000 in
/-- A matrix-compatible projected adjoint has the paper's affine metric
    decay once the remaining unprojected diffusion-and-transport gap holds. -/
theorem exists_affineFrame_projected_adjoint_decay
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (Q : Packet →L[ℝ] Packet) (hQadj : Q.adjoint = Q) (hQidem : ∀ x, Q (Q x) = Q x)
    (hQmatrix : ∀ (M : MatrixMap) x, Q (M.compLpL 2 volume x) = M.compLpL 2 volume (Q x))
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b)) (padding : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) (F' t) (Icc a b) t)
    (hgap : ∀ t ∈ Icc a b, ∀ x, Q x = x →
      κ * ‖affineFramePacketMetric (F t) x‖ ^ 2 ≤
        ⟪affineFramePacketMetric (F t) x,
          affineFramePacketMetric (F t) ((A t).adjoint x - affineFramePacketStretch (F t) (F' t) x)⟫_ℝ)
    (φ : Packet) (hφ : Q φ = φ) :
    ∃ z : ℝ → Packet, z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z
        ((hilbertPaddedGalerkinOperator Q (A t) padding).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, Q (z t) = z t) ∧
      (∀ t ∈ Icc a b, ‖affineFramePacketMetric (F t) (z t)‖ ≤
        Real.exp (-κ * (b - t)) * ‖affineFramePacketMetric (F b) φ‖) ∧
      (∫ t in a..b, ‖affineFramePacketMetric (F t) (z t)‖ ^ 2) ≤
        ‖affineFramePacketMetric (F b) φ‖ ^ 2 / (2 * κ) := by
  let G (t : ℝ) := affineFramePacketMetric (F t)
  let G' (t : ℝ) := affineFramePacketMetricDerivative (F t) (F' t)
  let S (t : ℝ) := affineFramePacketStretch (F t) (F' t)
  have hG (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt G (G' t) (Icc a b) t :=
    (affineFramePacketMetric_hasDerivWithinAt (hF t ht)).1
  have hcancel (t : ℝ) (ht : t ∈ Icc a b) (x : Packet) (_hx : Q x = x) :
      G' t x + G t (S t x) = 0 := (affineFramePacketMetric_hasDerivWithinAt (hF t ht)).2 x
  have hQG (t : ℝ) (_ht : t ∈ Icc a b) (x : Packet) : Q (G t x) = G t (Q x) :=
    hQmatrix (affineFrameInverseTranspose (F t)).toContinuousLinearMap x
  have hS (t : ℝ) (_ht : t ∈ Icc a b) (x : Packet) (hx : Q x = x) : Q (S t x) = S t x := by
    change Q ((complexAffineOperator ((spatialTranspose (F' t)).comp
      (spatialTranspose (F t).symm.toContinuousLinearMap))).compLpL 2 volume x) = S t x
    rw [hQmatrix, hx]
    rfl
  exact exists_backward_padded_adjoint_of_unprojected_metric_gap hab hκ Q hQadj hQidem
    A hA padding G G' S hG hcancel hQG hS hgap φ hφ

end NavierStokes
