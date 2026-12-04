import AffineCoreBilinearMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (MeasureTheory.volume : MeasureTheory.Measure V)
local notation "Packet" => MeasureTheory.Lp C³ 2 vol

/-- Postcomposing affine convection by a fixed detector gives a bounded
    bilinear test on the packet space. -/
noncomputable def affineCoreDetectedBilinear
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (L : Packet →L[ℝ] F) :
    Packet →L[ℝ] Packet →L[ℝ] F :=
  ((ContinuousLinearMap.compL ℝ Packet Packet F) L).comp (affineBesselConvectionBilinear G gInv)

theorem affineCoreDetectedBilinear_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (L : Packet →L[ℝ] F) (u v : Packet) :
    affineCoreDetectedBilinear G gInv L u v = L (affineBesselConvectionL1 G gInv u v) := rfl

theorem norm_affineCoreDetectedBilinear_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (L : Packet →L[ℝ] F) :
    ‖affineCoreDetectedBilinear G gInv L‖ ≤ ‖L‖ * affineBesselConvectionL1Bound G gInv := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg L) (affineBesselConvectionL1Bound_nonneg G gInv))
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (norm_nonneg L) (affineBesselConvectionL1Bound_nonneg G gInv)) (norm_nonneg u))
  intro v
  rw [affineCoreDetectedBilinear_apply]
  calc
    _ ≤ ‖L‖ * ‖affineBesselConvectionL1 G gInv u v‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (affineBesselConvectionL1Bound G gInv * (‖u‖ * ‖v‖)) :=
      mul_le_mul_of_nonneg_left (norm_affineBesselConvectionL1_le G gInv u v) (norm_nonneg L)
    _ = (‖L‖ * affineBesselConvectionL1Bound G gInv * ‖u‖) * ‖v‖ := by ring

end NavierStokes
