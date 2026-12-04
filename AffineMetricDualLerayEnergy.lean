import AffineLerayCommonKernel
import AffineDualFrameStretch
import AffineLoweredMetricSolenoidal
import AffineEuclideanLerayOrthogonal

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The adjoint of an affine Leray projection has ordinary solenoidal
    range, since all affine Leray projections have the same kernel. -/
theorem affinePhysicalLeray_adjoint_euclidean_range
    (D : C³ ≃L[ℂ] C³) (v : Packet) :
    affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      ((affinePhysicalLeray D).adjoint v) = (affinePhysicalLeray D).adjoint v := by
  let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
  let G := affinePhysicalLeray D
  have hGL : G.comp L = G := by
    apply ContinuousLinearMap.ext
    intro u
    exact affinePhysicalLeray_comp_commonKernel D (ContinuousLinearEquiv.refl ℂ C³) u
  have h := (ContinuousLinearMap.adjoint_comp G L).symm.trans
    (congrArg (fun X : Packet →L[ℝ] Packet => X.adjoint) hGL)
  rw [affineEuclideanLeray_selfAdjoint] at h
  exact congrArg (fun X : Packet →L[ℝ] Packet => X v) h

/-- The square of the dual metric factor lowers the ordinary solenoidal
    covector into the affine Leray range. -/
theorem affineDualMetric_square_is_metric_solenoidal
    (F : Space ≃L[ℝ] Space) (z : Packet)
    (hz : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z = z) :
    let H := affineFramePacketDualMetric F
    let G := affinePhysicalLeray (affineFrameInverseTranspose F)
    G (H.adjoint (H z)) = H.adjoint (H z) := by
  intro H G
  let D := affineFrameInverseTranspose F
  have hH : H = affineMatrixLpLift D.symm.toContinuousLinearMap.adjoint :=
    affinePointwiseOperator_adjoint D.symm.toContinuousLinearMap
  have hHadj : H.adjoint = affineMatrixLpLift D.symm.toContinuousLinearMap := by
    change (affineMatrixLpLift D.symm.toContinuousLinearMap).adjoint.adjoint = _
    exact ContinuousLinearMap.adjoint_adjoint _
  have hmetric : H.adjoint (H z) = affineLoweredPacket D z := by
    calc
      _ = affineMatrixLpLift D.symm.toContinuousLinearMap
          (affineMatrixLpLift D.symm.toContinuousLinearMap.adjoint z) := by
            rw [hHadj, hH]
            rfl
      _ = affineMatrixLpLift
          (D.symm.toContinuousLinearMap.comp D.symm.toContinuousLinearMap.adjoint) z :=
        (affineMatrixLpLift_comp_apply D.symm.toContinuousLinearMap D.symm.toContinuousLinearMap.adjoint z).symm
      _ = _ := rfl
  rw [hmetric]
  exact affineLoweredPacket_is_metric_solenoidal D z hz

set_option maxHeartbeats 6000000 in
/-- On a solenoidal test, the affine Leray adjoint can be inserted into
    the second argument of the dual-metric energy pairing. -/
theorem affineDualMetric_leray_pairing
    (F : Space ≃L[ℝ] Space) (z v : Packet)
    (hz : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z = z) :
    let H := affineFramePacketDualMetric F
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let G := affinePhysicalLeray (affineFrameInverseTranspose F)
    ⟪H z, H (L (G.adjoint v))⟫_ℝ = ⟪H z, H v⟫_ℝ := by
  intro H L G
  have hrange : L (G.adjoint v) = G.adjoint v :=
    affinePhysicalLeray_adjoint_euclidean_range (affineFrameInverseTranspose F) v
  have hsol : G (H.adjoint (H z)) = H.adjoint (H z) :=
    affineDualMetric_square_is_metric_solenoidal F z hz
  rw [hrange]
  calc
    _ = ⟪H.adjoint (H z), G.adjoint v⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_left H (G.adjoint v) (H z)).symm
    _ = ⟪G (H.adjoint (H z)), v⟫_ℝ := ContinuousLinearMap.adjoint_inner_right G _ _
    _ = ⟪H.adjoint (H z), v⟫_ℝ := by rw [hsol]
    _ = _ := ContinuousLinearMap.adjoint_inner_left H v (H z)

end NavierStokes
