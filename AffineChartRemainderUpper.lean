import AffineMetricChartDriftStretch

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "MatrixMap" => (C³ →L[ℂ] C³)

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxHeartbeats 3000000 in
/-- The actual chart-drift gradient remainder has an operator norm bound,
    in addition to its metric-work bound, under the same coefficient and
    frame-operator controls. -/
theorem norm_affineMetricChartDriftGradientStretch_le
    (F : Space ≃L[ℝ] Space) (ρ : Fin 3 → 𝓢(V, ℝ))
    {D L I G Gi : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (hI : 0 ≤ I)
    (hG : 0 ≤ G) (hGi : 0 ≤ Gi)
    (hgrad : ∀ i j : Fin 3, ∀ y, |(∂ₛ (e i) (ρ j)) y| ≤ D)
    (hLbound : ‖affineMatrixLpLift (complexAffineOperator F.toContinuousLinearMap)‖ ≤ L)
    (hIbound : ‖affineMatrixLpLift (complexAffineOperator F.symm.toContinuousLinearMap)‖ ≤ I)
    (hGbound : ‖affineFramePacketMetric F‖ ≤ G)
    (hGibound : ‖affineMatrixLpLift (affineFrameInverseTranspose F).symm.toContinuousLinearMap‖ ≤ Gi) :
    ‖affineMetricChartDriftGradientStretch F ρ‖ ≤ Gi * (L * ((9 * D) * (I * G))) := by
  let A := affineMatrixLpLift (complexAffineOperator F.toContinuousLinearMap)
  let Ai := affineMatrixLpLift (complexAffineOperator F.symm.toContinuousLinearMap)
  let P := affineFramePacketMetric F
  let Pi := affineMatrixLpLift (affineFrameInverseTranspose F).symm.toContinuousLinearMap
  let S := schwartzDriftGradientStretch ρ
  have hbound : 0 ≤ Gi * (L * ((9 * D) * (I * G))) := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hbound
  intro u
  change ‖Pi (A (S (Ai (P u))))‖ ≤ Gi * (L * ((9 * D) * (I * G))) * ‖u‖
  have hP : ‖P u‖ ≤ G * ‖u‖ := P.le_of_opNorm_le hGbound _
  have hAi : ‖Ai (P u)‖ ≤ I * ‖P u‖ := Ai.le_of_opNorm_le hIbound _
  have hS : ‖S (Ai (P u))‖ ≤ (9 * D) * ‖Ai (P u)‖ :=
    norm_schwartzDriftGradientStretch_le ρ hD hgrad _
  have hA : ‖A (S (Ai (P u)))‖ ≤ L * ‖S (Ai (P u))‖ := A.le_of_opNorm_le hLbound _
  have hPi : ‖Pi (A (S (Ai (P u))))‖ ≤ Gi * ‖A (S (Ai (P u)))‖ :=
    Pi.le_of_opNorm_le hGibound _
  calc
    _ ≤ Gi * ‖A (S (Ai (P u)))‖ := hPi
    _ ≤ Gi * (L * ‖S (Ai (P u))‖) := mul_le_mul_of_nonneg_left hA hGi
    _ ≤ Gi * (L * ((9 * D) * ‖Ai (P u)‖)) := by gcongr
    _ ≤ Gi * (L * ((9 * D) * (I * ‖P u‖))) := by gcongr
    _ ≤ Gi * (L * ((9 * D) * (I * (G * ‖u‖)))) := by gcongr
    _ = _ := by ring

end NavierStokes
