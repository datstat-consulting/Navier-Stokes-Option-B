import AffineFrameAdjointDecay

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

private theorem norm_affineMatrixLpLift_le (M : MatrixMap) : ‖affineMatrixLpLift M‖ ≤ ‖M‖ := by
  change ‖(M.compLpL 2 (volume : Measure V)).restrictScalars ℝ‖ ≤ ‖M‖
  rw [ContinuousLinearMap.norm_restrictScalars]
  exact M.norm_compLpL_le

/-- The affine one-form stretch is bounded by the frame derivative and
    inverse frame; this is the operator bound used on a stopped jet. -/
theorem norm_affineFramePacketStretch_le
    (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space) {J E : ℝ}
    (hJ : 0 ≤ J) (hE : 0 ≤ E)
    (hF' : ‖F'‖ ≤ J) (hFinv : ‖F.symm.toContinuousLinearMap‖ ≤ E) :
    ‖affineFramePacketStretch F F'‖ ≤
      ‖complexAffineOperator‖ * ((‖spatialTranspose‖ * J) * (‖spatialTranspose‖ * E)) := by
  let X := spatialTranspose F'
  let Y := spatialTranspose F.symm.toContinuousLinearMap
  have hX : ‖X‖ ≤ ‖spatialTranspose‖ * J :=
    (spatialTranspose.le_opNorm F').trans (mul_le_mul_of_nonneg_left hF' (norm_nonneg _))
  have hY : ‖Y‖ ≤ ‖spatialTranspose‖ * E :=
    (spatialTranspose.le_opNorm F.symm.toContinuousLinearMap).trans
      (mul_le_mul_of_nonneg_left hFinv (norm_nonneg _))
  have hXnonneg : 0 ≤ ‖spatialTranspose‖ * J := by positivity
  have hXY : ‖X.comp Y‖ ≤ (‖spatialTranspose‖ * J) * (‖spatialTranspose‖ * E) :=
    (ContinuousLinearMap.opNorm_comp_le X Y).trans
      (mul_le_mul hX hY (norm_nonneg Y) hXnonneg)
  have hComplexNonneg : 0 ≤ ‖complexAffineOperator‖ := by positivity
  change ‖affineMatrixLpLift (complexAffineOperator (X.comp Y))‖ ≤ _
  calc
    _ ≤ ‖complexAffineOperator (X.comp Y)‖ := norm_affineMatrixLpLift_le _
    _ ≤ ‖complexAffineOperator‖ * ‖X.comp Y‖ := complexAffineOperator.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left hXY hComplexNonneg

/-- If the frame obeys a bounded affine-jet equation, its derivative
    has the bound needed by the stretch estimate. -/
theorem norm_affineFramePacketStretch_le_of_jet
    (F : Space ≃L[ℝ] Space) (F' A : Space →L[ℝ] Space) {J E E' : ℝ}
    (hJ : 0 ≤ J) (hE : 0 ≤ E) (hE' : 0 ≤ E')
    (hA : ‖A‖ ≤ J) (hF : ‖F.toContinuousLinearMap‖ ≤ E)
    (hFinv : ‖F.symm.toContinuousLinearMap‖ ≤ E') (hode : F' = A.comp F.toContinuousLinearMap) :
    ‖affineFramePacketStretch F F'‖ ≤
      ‖complexAffineOperator‖ * ((‖spatialTranspose‖ * (J * E)) * (‖spatialTranspose‖ * E')) := by
  have hF' : ‖F'‖ ≤ J * E := by
    rw [hode]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA hF (norm_nonneg _) hJ)
  exact norm_affineFramePacketStretch_le F F' (mul_nonneg hJ hE) hE' hF' hFinv

end NavierStokes
