import AffineSolenoidalComplementWork
import ContinuousInteriorDetector

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- Charged complementary work forces either Fourier-band escape or a
    non-solenoidal cutoff-field defect strictly inside the window. -/
theorem solenoidalComplement_charged_work_forces_interior_defect
    {K : Set V} (hK : IsCompact K) {a b δ Z : ℝ} (hab : a < b) (hδ : 0 < δ) (hZ : 0 < Z)
    (U g : ℝ → Packet) (hU : ContinuousOn U (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hgnorm : ∀ t ∈ Icc a b, ‖g t‖ ≤ Z) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let Q := (annularEuclideanSolenoidalBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    δ ≤ |∫ t in a..b, ⟪U t, g t - Q (g t)⟫_ℝ| →
      (∃ t ∈ Ioo a b, ((δ / 2) / (Z * (b - a))) / 2 < ‖U t - P (U t)‖) ∨
      ∃ t ∈ Ioo a b, ((δ / 2) / (Z * (b - a))) / 2 < ‖U t - L (U t)‖ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
    (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  intro P Q L hcharge
  have hoff : ContinuousOn (fun t => U t - P (U t)) (Icc a b) :=
    hU.sub (P.continuous.comp_continuousOn hU)
  have hgrad : ContinuousOn (fun t => P (U t - L (U t))) (Icc a b) :=
    P.continuous.comp_continuousOn (hU.sub (L.continuous.comp_continuousOn hU))
  rcases solenoidalComplement_detector_work_split hK hab.le U g hU hg hcharge with hband | hpressure
  · left
    exact continuous_detectorWork_forces_interior_state_norm hab (by positivity) hZ (fun t => U t - P (U t)) g hoff hg hgnorm hband
  · right
    obtain ⟨t, ht, hsize⟩ := continuous_detectorWork_forces_interior_state_norm hab (by positivity) hZ
      (fun t => P (U t - L (U t))) g hgrad hg hgnorm hpressure
    exact ⟨t, ht, hsize.trans_le ((packetFourierBand K).norm_starProjection_apply_le _)⟩

end NavierStokes
