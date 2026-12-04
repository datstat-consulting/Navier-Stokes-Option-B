import AffineFrameAdjointDecay
import AffineMatrixProjection

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The dual of the inverse-transpose metric factor used for the forward
    affine one-form. -/
noncomputable def affineFramePacketDualMetric (F : Space ≃L[ℝ] Space) : Packet →L[ℝ] Packet :=
  (affineMatrixLpLift (affineFrameInverseTranspose F).symm.toContinuousLinearMap).adjoint

/-- Its derivative for a differentiable affine frame. -/
noncomputable def affineFramePacketDualMetricDerivative (F' : Space →L[ℝ] Space) : Packet →L[ℝ] Packet :=
  (affineMatrixLpLift (complexAffineOperator (spatialTranspose F'))).adjoint

private theorem affineFrame_inverseMetric_comp (F : Space ≃L[ℝ] Space) (u : Packet) :
    affineMatrixLpLift (affineFrameInverseTranspose F).symm.toContinuousLinearMap
      (affineFramePacketMetric F u) = u := by
  let D := affineFrameInverseTranspose F
  change affineMatrixLpLift D.symm.toContinuousLinearMap
    (affineMatrixLpLift D.toContinuousLinearMap u) = u
  rw [← affineMatrixLpLift_comp_apply]
  have hD : D.symm.toContinuousLinearMap.comp D.toContinuousLinearMap = ContinuousLinearMap.id ℂ C³ := by
    apply ContinuousLinearMap.ext
    intro v
    exact D.symm_apply_apply v
  rw [hD]
  exact affinePointwiseOperatorFamily_id u

/-- The forward metric factor and the dual metric factor preserve the
    original real packet pairing. -/
theorem affineFrame_dualMetric_pairing (F : Space ≃L[ℝ] Space) (u v : Packet) :
    ⟪affineFramePacketMetric F u, affineFramePacketDualMetric F v⟫_ℝ = ⟪u, v⟫_ℝ := by
  let Q := affineMatrixLpLift (affineFrameInverseTranspose F).symm.toContinuousLinearMap
  calc
    _ = ⟪Q (affineFramePacketMetric F u), v⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right Q (affineFramePacketMetric F u) v
    _ = _ := by rw [affineFrame_inverseMetric_comp]

private theorem affineFrame_stretch_inverseMetric (F : Space ≃L[ℝ] Space)
    (F' : Space →L[ℝ] Space) :
    (affineFramePacketStretch F F').comp
      (affineMatrixLpLift (affineFrameInverseTranspose F).symm.toContinuousLinearMap) =
        affineMatrixLpLift (complexAffineOperator (spatialTranspose F')) := by
  have hm : ((spatialTranspose F').comp (spatialTranspose F.symm.toContinuousLinearMap)).comp
      (spatialTranspose F.toContinuousLinearMap) = spatialTranspose F' := by
    ext x i
    simp only [ContinuousLinearMap.comp_apply, spatialTranspose_symm_apply]
  apply ContinuousLinearMap.ext
  intro u
  change affineMatrixLpLift (complexAffineOperator ((spatialTranspose F').comp
      (spatialTranspose F.symm.toContinuousLinearMap)))
      (affineMatrixLpLift (complexAffineOperator (spatialTranspose F.toContinuousLinearMap)) u) = _
  rw [← affineMatrixLpLift_comp_apply, ← complexAffineOperator_comp, hm]

/-- The dual metric factor differentiates with the opposite-adjoint stretch
    required in the backward equation. -/
theorem affineFramePacketDualMetric_hasDerivWithinAt {J : Set ℝ} {t : ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J t) :
    HasDerivWithinAt (fun s => affineFramePacketDualMetric (F s))
        (affineFramePacketDualMetricDerivative F') J t ∧
      ∀ u : Packet, affineFramePacketDualMetricDerivative F' u +
        affineFramePacketDualMetric (F t) (-(affineFramePacketStretch (F t) F').adjoint u) = 0 := by
  have hmatrix : HasDerivWithinAt
      (fun s => complexAffineOperator (spatialTranspose (F s).toContinuousLinearMap))
      (complexAffineOperator (spatialTranspose F')) J t :=
    complexAffineOperator.hasFDerivAt.comp_hasDerivWithinAt t
      (spatialTranspose.hasFDerivAt.comp_hasDerivWithinAt t hF)
  have hlift := affineMatrixLpLift_hasDerivWithinAt hmatrix
  let Adj : (Packet →L[ℝ] Packet) →L[ℝ] (Packet →L[ℝ] Packet) :=
    ContinuousLinearMap.adjointAux (𝕜 := ℝ) (E := Packet) (F := Packet)
  have hder := Adj.hasFDerivAt.comp_hasDerivWithinAt t hlift
  refine ⟨?_, ?_⟩
  · exact hder
  · intro u
    have h := (ContinuousLinearMap.adjoint_comp (affineFramePacketStretch (F t) F')
      (affineMatrixLpLift (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap)).symm.trans
        (congrArg (fun A : Packet →L[ℝ] Packet => A.adjoint) (affineFrame_stretch_inverseMetric (F t) F'))
    change (affineFramePacketDualMetric (F t)).comp
      ((affineFramePacketStretch (F t) F').adjoint) = affineFramePacketDualMetricDerivative F' at h
    have hu := congrArg (fun T : Packet →L[ℝ] Packet => T u) h
    change affineFramePacketDualMetric (F t) ((affineFramePacketStretch (F t) F').adjoint u) =
      affineFramePacketDualMetricDerivative F' u at hu
    rw [map_neg, ← hu, add_neg_cancel]

end NavierStokes
