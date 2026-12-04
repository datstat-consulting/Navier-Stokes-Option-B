import AffineChartRemainderUpper

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

private theorem norm_affineMatrixLift_le (M : MatrixMap) : ‖affineMatrixLpLift M‖ ≤ ‖M‖ := by
  change ‖(M.compLpL 2 (volume : Measure V)).restrictScalars ℝ‖ ≤ ‖M‖
  rw [ContinuousLinearMap.norm_restrictScalars]
  exact M.norm_compLpL_le

set_option maxHeartbeats 5000000 in
/-- The chart-gradient remainder is uniformly bounded by the drift
    Jacobian and the two affine frame norms. -/
theorem norm_affineMetricChartDriftGradientStretch_le_of_frame_bounds
    (F : Space ≃L[ℝ] Space) (ρ : Fin 3 → 𝓢(V, ℝ))
    {D Ef Ei : ℝ} (hD : 0 ≤ D) (hEf : 0 ≤ Ef) (hEi : 0 ≤ Ei)
    (hgrad : ∀ i j : Fin 3, ∀ y, |(∂ₛ (e i) (ρ j)) y| ≤ D)
    (hF : ‖F.toContinuousLinearMap‖ ≤ Ef) (hFi : ‖F.symm.toContinuousLinearMap‖ ≤ Ei) :
    ‖affineMetricChartDriftGradientStretch F ρ‖ ≤
      ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * Ef) *
        ((‖complexAffineOperator‖ * Ef) * ((9 * D) *
          ((‖complexAffineOperator‖ * Ei) * ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * Ei)))) := by
  let k := ‖complexAffineOperator‖
  let t := ‖spatialTranspose‖
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hL : ‖affineMatrixLpLift (complexAffineOperator F.toContinuousLinearMap)‖ ≤ k * Ef :=
    (norm_affineMatrixLift_le _).trans
      ((complexAffineOperator.le_opNorm _).trans (mul_le_mul_of_nonneg_left hF hk))
  have hI : ‖affineMatrixLpLift (complexAffineOperator F.symm.toContinuousLinearMap)‖ ≤ k * Ei :=
    (norm_affineMatrixLift_le _).trans
      ((complexAffineOperator.le_opNorm _).trans (mul_le_mul_of_nonneg_left hFi hk))
  have hG : ‖affineFramePacketMetric F‖ ≤ (k * t) * Ei := by
    change ‖affineMatrixLpLift (affineFrameInverseTranspose F).toContinuousLinearMap‖ ≤ _
    exact (norm_affineMatrixLift_le _).trans
      ((norm_affineFrameInverseTranspose_le F).trans (mul_le_mul_of_nonneg_left hFi (mul_nonneg hk ht)))
  have hGi : ‖affineMatrixLpLift (affineFrameInverseTranspose F).symm.toContinuousLinearMap‖ ≤
      (k * t) * Ef :=
    (norm_affineMatrixLift_le _).trans
      ((norm_affineFrameInverseTranspose_inv_le F).trans (mul_le_mul_of_nonneg_left hF (mul_nonneg hk ht)))
  exact norm_affineMetricChartDriftGradientStretch_le F ρ hD
    (mul_nonneg hk hEf) (mul_nonneg hk hEi) (mul_nonneg (mul_nonneg hk ht) hEi)
    (mul_nonneg (mul_nonneg hk ht) hEf) hgrad hL hI hG hGi

end NavierStokes
