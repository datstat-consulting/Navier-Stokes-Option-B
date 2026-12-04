import AffineDualMetricDecayNorm
import AffineChartRemainderFrameBound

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
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem norm_affineMatrixLift_le' (M : MatrixMap) : ‖affineMatrixLpLift M‖ ≤ ‖M‖ := by
  change ‖(M.compLpL 2 (volume : Measure V)).restrictScalars ℝ‖ ≤ ‖M‖
  rw [ContinuousLinearMap.norm_restrictScalars]
  exact M.norm_compLpL_le

private theorem norm_realAdjoint_apply_le' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (x : H) :
    ‖A.adjoint x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := A.adjoint.le_opNorm x
  rw [ContinuousLinearMap.adjoint.norm_map] at h
  exact h

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- A compact affine frame class gives one test-independent conversion
    from dual-metric decay to ordinary packet decay. -/
theorem affineDualMetric_decay_norm_uniform
    {a b κ E : ℝ} (hE : 0 ≤ E) (F : ℝ → Space ≃L[ℝ] Space) (z : ℝ → Packet) (φ : Packet)
    (hφ : ‖φ‖ ≤ 1) (hb : b ∈ Icc a b)
    (hframe : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ E)
    (hdecay : ∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
      Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) :
    let C := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
    0 < C ∧ ∀ t ∈ Icc a b, ‖z t‖ ≤ C * Real.exp (-κ * (b - t)) := by
  intro C
  let m := (‖complexAffineOperator‖ * ‖spatialTranspose‖) * E
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hG (t : ℝ) (ht : t ∈ Icc a b) : ‖affineFramePacketMetric (F t)‖ ≤ m := by
    change ‖affineMatrixLpLift (affineFrameInverseTranspose (F t)).toContinuousLinearMap‖ ≤ _
    exact (norm_affineMatrixLift_le' _).trans
      ((norm_affineFrameInverseTranspose_le (F t)).trans
        (mul_le_mul_of_nonneg_left (hframe t ht).2 (by positivity)))
  have hφbound : ‖affineFramePacketDualMetric (F b) φ‖ ≤ m := by
    have hA : ‖affineMatrixLpLift (affineFrameInverseTranspose (F b)).symm.toContinuousLinearMap‖ ≤ m :=
      (norm_affineMatrixLift_le' _).trans
        ((norm_affineFrameInverseTranspose_inv_le (F b)).trans
          (mul_le_mul_of_nonneg_left (hframe b hb).1 (by positivity)))
    calc
      _ ≤ ‖affineMatrixLpLift (affineFrameInverseTranspose (F b)).symm.toContinuousLinearMap‖ * ‖φ‖ :=
        norm_realAdjoint_apply_le' _ φ
      _ ≤ m * 1 := mul_le_mul hA hφ (norm_nonneg _) hm
      _ = m := mul_one m
  refine ⟨by dsimp [C]; positivity, ?_⟩
  intro t ht
  calc
    _ ≤ ‖affineFramePacketMetric (F t)‖ * ‖affineFramePacketDualMetric (F t) (z t)‖ :=
      affineFrame_dualMetric_norm_lower (F t) (z t)
    _ ≤ m * ‖affineFramePacketDualMetric (F t) (z t)‖ :=
      mul_le_mul_of_nonneg_right (hG t ht) (norm_nonneg _)
    _ ≤ m * (Real.exp (-κ * (b - t)) * m) :=
      mul_le_mul_of_nonneg_left ((hdecay t ht).trans
        (mul_le_mul_of_nonneg_left hφbound (Real.exp_pos _).le)) hm
    _ ≤ C * Real.exp (-κ * (b - t)) := by
      dsimp only [C, m]
      have h := Real.exp_pos (-κ * (b - t))
      nlinarith [sq_nonneg ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E)]

end NavierStokes
