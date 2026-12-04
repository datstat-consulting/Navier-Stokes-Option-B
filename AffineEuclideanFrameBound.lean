import AffinePressureExterior
import AffineBesselLeray

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap

/-- The Euclidean-coordinate frame is bounded by the original affine
    frame and the two fixed coordinate-change norms. -/
theorem norm_euclideanPressureFrame_le (F : Space ≃L[ℝ] Space) :
    let chart := EuclideanSpace.equiv (Fin 3) ℝ
    ‖(euclideanPressureFrame F).toContinuousLinearMap‖ ≤
      ‖chart.symm.toContinuousLinearMap‖ * ‖F.toContinuousLinearMap‖ * ‖chart.toContinuousLinearMap‖ := by
  let chart := EuclideanSpace.equiv (Fin 3) ℝ
  change ‖chart.symm.toContinuousLinearMap.comp (F.toContinuousLinearMap.comp chart.toContinuousLinearMap)‖ ≤ _
  calc
    _ ≤ ‖chart.symm.toContinuousLinearMap‖ * ‖F.toContinuousLinearMap.comp chart.toContinuousLinearMap‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖chart.symm.toContinuousLinearMap‖ * (‖F.toContinuousLinearMap‖ * ‖chart.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by ring

/-- The inverse of the metric factor has a fixed linear norm bound in
    terms of the forward affine frame. -/
theorem norm_affineFrameInverseTranspose_symm_le (F : Space ≃L[ℝ] Space) :
    ‖(affineFrameInverseTranspose F).symm.toContinuousLinearMap‖ ≤
      ‖complexAffineOperator‖ * ‖spatialTranspose‖ * ‖F.toContinuousLinearMap‖ := by
  exact norm_affineFrameInverseTranspose_inv_le F

end NavierStokes
