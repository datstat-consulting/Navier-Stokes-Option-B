import AffineDualDriftWork
import AffineBandGeneratorBounds
import AffineBandStretchUpper
import AffineBandSchwartzDrift
import AffineBesselLeray
import AffineBandlimitedHilbert

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- Common frame and inverse-frame bounds control the affine Leray map. -/
theorem norm_affineFramePhysicalLeray_le_of_bounds
    (F : Space ≃L[ℝ] Space) {E Einv : ℝ} (hE : 0 ≤ E) (hEinv : 0 ≤ Einv)
    (hF : ‖F.toContinuousLinearMap‖ ≤ E) (hFinv : ‖F.symm.toContinuousLinearMap‖ ≤ Einv) :
    ‖affinePhysicalLeray (affineFrameInverseTranspose F)‖ ≤
      ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) *
        ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * Einv) := by
  have hc : 0 ≤ ‖complexAffineOperator‖ * ‖spatialTranspose‖ := by positivity
  apply (norm_affinePhysicalLeray_le (affineFrameInverseTranspose F)).trans
  apply mul_le_mul
  · exact (norm_affineFrameInverseTranspose_inv_le F).trans (mul_le_mul_of_nonneg_left hF hc)
  · exact (norm_affineFrameInverseTranspose_le F).trans (mul_le_mul_of_nonneg_left hFinv hc)
  · exact norm_nonneg _
  · positivity

set_option maxHeartbeats 5000000 in
/-- A band-coordinate norm and a pointwise drift bound control the
    compressed drift operator uniformly over all such coefficients. -/
theorem norm_affineCompactBandDrift_le_of_bounds
    {K : Set V} (hK : IsCompact K) (C : Packet →L[ℝ] Packet)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M : ℝ} (hM : 0 ≤ M) (hρ : ∀ i y, |ρ i y| ≤ M) :
    ‖affineCompactBandDrift hK C ρ‖ ≤ (9 * (2 * Real.pi) * M) * ‖C‖ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖P (physicalBesselSchwartzDrift 1 le_rfl ρ (C (P x)))‖ ≤
    ((9 * (2 * Real.pi) * M) * ‖C‖) * ‖x‖
  calc
    _ ≤ ‖physicalBesselSchwartzDrift 1 le_rfl ρ (C (P x))‖ :=
      (packetFourierBand K).norm_starProjection_apply_le _
    _ ≤ (9 * (2 * Real.pi) * M) * ‖C (P x)‖ :=
      norm_physicalBesselSchwartzDrift_le_of_bound ρ hM hρ _
    _ ≤ (9 * (2 * Real.pi) * M) * (‖C‖ * ‖P x‖) :=
      mul_le_mul_of_nonneg_left (C.le_opNorm _) (by positivity)
    _ ≤ (9 * (2 * Real.pi) * M) * (‖C‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((packetFourierBand K).norm_starProjection_apply_le x) (norm_nonneg C)) (by positivity)
    _ = _ := by ring

end NavierStokes

