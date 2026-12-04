import AffineMetricProjectedDetectorBound
import AffineBandGeneratorBounds
import AffineBandStretchUpper
import AffineBandSchwartzDrift
import AffineBesselLeray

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

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- Common bounds for the frame, its derivative, and the cutoff drift give
    one explicit detector bound valid for every chart with those bounds. -/
theorem affineMetricOrderZeroDetector_compactClass_bound
    {ι : Type*} {K : Set V} (hK : IsCompact K) {J : Set ℝ}
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (C : Packet →L[ℝ] Packet)
    {E Einv jet M Z : ℝ} (hE : 0 ≤ E) (hEinv : 0 ≤ Einv)
    (hjet : 0 ≤ jet) (hM : 0 ≤ M) (hZ : 0 ≤ Z)
    (hF : ∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ E)
    (hFinv : ∀ t ∈ J, ‖(F t).symm.toContinuousLinearMap‖ ≤ Einv)
    (hF' : ∀ t ∈ J, ‖F' t‖ ≤ jet)
    (hρ : ∀ t ∈ J, ∀ i y, |ρ t i y| ≤ M)
    (w : ι → ℝ → Packet) (hw : ∀ i t, t ∈ J → ‖w i t‖ ≤ Z) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let S (t : ℝ) := affineFramePacketStretch (F t) (F' t)
    let T (t : ℝ) := affineCompactBandDrift hK C (ρ t)
    let c := ‖complexAffineOperator‖ * ‖spatialTranspose‖
    let gBound := (c * E) * (c * Einv)
    let sBound := ‖complexAffineOperator‖ * ((‖spatialTranspose‖ * jet) * (‖spatialTranspose‖ * Einv))
    let tBound := (9 * (2 * Real.pi) * M) * ‖C‖
    ∀ i t, t ∈ J → ‖affineMetricOrderZeroLeakageDetector P G S T w i t‖ ≤
      ((sBound + tBound) * (1 + gBound)) * Z := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P G S T c gBound sBound tBound
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hg : 0 ≤ gBound := by dsimp only [gBound]; positivity
  have hs : 0 ≤ sBound := by dsimp only [sBound]; positivity
  have hd : 0 ≤ tBound := by dsimp only [tBound]; positivity
  have hG (t : ℝ) (ht : t ∈ J) : ‖G t‖ ≤ gBound := by
    apply (norm_affinePhysicalLeray_le (affineFrameInverseTranspose (F t))).trans
    apply mul_le_mul
    · exact (norm_affineFrameInverseTranspose_inv_le (F t)).trans
        (mul_le_mul_of_nonneg_left (hF t ht) hc)
    · exact (norm_affineFrameInverseTranspose_le (F t)).trans
        (mul_le_mul_of_nonneg_left (hFinv t ht) hc)
    · exact norm_nonneg _
    · positivity
  have hS (t : ℝ) (ht : t ∈ J) : ‖S t‖ ≤ sBound :=
    norm_affineFramePacketStretch_le (F t) (F' t) hjet hEinv (hF' t ht) (hFinv t ht)
  have hT (t : ℝ) (ht : t ∈ J) : ‖T t‖ ≤ tBound := by
    apply ContinuousLinearMap.opNorm_le_bound _ hd
    intro x
    change ‖P (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (C (P x)))‖ ≤ tBound * ‖x‖
    calc
      _ ≤ ‖physicalBesselSchwartzDrift 1 le_rfl (ρ t) (C (P x))‖ :=
        (packetFourierBand K).norm_starProjection_apply_le _
      _ ≤ (9 * (2 * Real.pi) * M) * ‖C (P x)‖ :=
        norm_physicalBesselSchwartzDrift_le_of_bound (ρ t) hM (hρ t ht) _
      _ ≤ (9 * (2 * Real.pi) * M) * (‖C‖ * ‖P x‖) :=
        mul_le_mul_of_nonneg_left (C.le_opNorm _) (by positivity)
      _ ≤ (9 * (2 * Real.pi) * M) * (‖C‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((packetFourierBand K).norm_starProjection_apply_le x) (norm_nonneg C)) (by positivity)
      _ = tBound * ‖x‖ := by dsimp only [tBound]; ring
  exact affineMetricOrderZeroLeakageDetector_contractive_uniform_bound hg hs hd hZ P
    (packetFourierBand K).starProjection_norm_le G S T w hG hS hT hw

end NavierStokes
