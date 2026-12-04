import AffineLerayCommonKernel

open MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ (C³ →L[ℂ] C³) := IsScalarTower.restrictScalars ℝ ℂ (C³ →L[ℂ] C³)

set_option maxHeartbeats 6000000 in
/-- The physical affine Leray operator varies continuously with a frame
    and its inverse. -/
theorem continuousOn_affineFramePhysicalLeray {J : Set ℝ}
    (F : ℝ → Space ≃L[ℝ] Space)
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) J)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J) :
    ContinuousOn (fun t => affinePhysicalLeray (affineFrameInverseTranspose (F t))) J := by
  let G (t : ℝ) := affineFrameInverseTranspose (F t)
  have hG : ContinuousOn (fun t => (G t).toContinuousLinearMap) J :=
    complexAffineOperator.continuous.comp_continuousOn (spatialTranspose.continuous.comp_continuousOn hFinv)
  have hGi : ContinuousOn (fun t => (G t).symm.toContinuousLinearMap) J := by
    change ContinuousOn (fun t => complexAffineOperator (spatialTranspose (F t).toContinuousLinearMap)) J
    exact complexAffineOperator.continuous.comp_continuousOn (spatialTranspose.continuous.comp_continuousOn hF)
  have hcoord : ContinuousOn (fun t => affineBesselLerayCoordinate (G t)) J := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact continuous_affineBesselLerayCoordinate
      (continuousOn_iff_continuous_restrict.mp hG) (continuousOn_iff_continuous_restrict.mp hGi)
  let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.restrictScalars ℝ
  change ContinuousOn (fun t => T.symm.toContinuousLinearMap.comp
    ((affineBesselLerayCoordinate (G t)).comp T.toContinuousLinearMap)) J
  exact continuousOn_const.clm_comp (hcoord.clm_comp continuousOn_const)

end NavierStokes
