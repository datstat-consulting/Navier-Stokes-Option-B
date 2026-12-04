import AffineDualRemainderWork
import AffineLerayTimeContinuity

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

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000 in
/-- Dual-metric decay on a compact chart interval implies ordinary L²
    decay with a finite positive constant. -/
theorem exists_norm_decay_of_affineDualMetric_decay
    {a b κ : ℝ} (F : ℝ → Space ≃L[ℝ] Space) (z : ℝ → Packet) (φ : Packet)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b))
    (hdecay : ∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
      Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) :
    ∃ C > (0 : ℝ), ∀ t ∈ Icc a b, ‖z t‖ ≤ C * Real.exp (-κ * (b - t)) := by
  let G (t : ℝ) := affineFramePacketMetric (F t)
  have hG : ContinuousOn G (Icc a b) := by
    exact affineMatrixLpLift.continuous.comp_continuousOn
      (complexAffineOperator.continuous.comp_continuousOn
        (spatialTranspose.continuous.comp_continuousOn hFinv))
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  let C := 1 + |D| * (1 + ‖affineFramePacketDualMetric (F b) φ‖)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro t ht
  have hGbound : ‖G t‖ ≤ |D| := (hD t ht).trans (le_abs_self D)
  have hCoeff : |D| * ‖affineFramePacketDualMetric (F b) φ‖ ≤ C := by
    dsimp only [C]
    nlinarith [abs_nonneg D]
  calc
    _ ≤ ‖G t‖ * ‖affineFramePacketDualMetric (F t) (z t)‖ := affineFrame_dualMetric_norm_lower (F t) (z t)
    _ ≤ |D| * ‖affineFramePacketDualMetric (F t) (z t)‖ :=
      mul_le_mul_of_nonneg_right hGbound (norm_nonneg _)
    _ ≤ |D| * (Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) :=
      mul_le_mul_of_nonneg_left (hdecay t ht) (abs_nonneg D)
    _ = (|D| * ‖affineFramePacketDualMetric (F b) φ‖) * Real.exp (-κ * (b - t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (Real.exp_pos _).le

end NavierStokes
