import AffineSolenoidalProjectionFactorization
import IntervalWorkSplit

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
/-- Complementary detector work separates into Fourier-band escape and
    the band-projected non-solenoidal cutoff field. -/
theorem solenoidalComplement_detector_pairing_split
    {K : Set V} (hK : IsCompact K) (u g : Packet) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let Q := (annularEuclideanSolenoidalBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    ⟪u, g - Q g⟫_ℝ = ⟪u - P u, g⟫_ℝ + ⟪P (u - L u), g⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
    (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  intro P Q L
  have hP : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hL : L.adjoint = L := affineEuclideanLeray_selfAdjoint
  have hpairP (x y : Packet) : ⟪x, P y⟫_ℝ = ⟪P x, y⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right P x y
    rw [hP] at h
    exact h
  have hpairL (x y : Packet) : ⟪x, L y⟫_ℝ = ⟪L x, y⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right L x y
    rw [hL] at h
    exact h
  have hQ : Q g = P (L g) := annularSolenoidalProjection_eq_bandLeray hK g
  have hcomm : P (L u) = L (P u) :=
    affineEuclideanLeray_commutes_bandProjection hK.isClosed.measurableSet u
  calc
    ⟪u, g - Q g⟫_ℝ = ⟪u, g⟫_ℝ - ⟪u, P (L g)⟫_ℝ := by rw [inner_sub_right, hQ]
    _ = ⟪u, g⟫_ℝ - ⟪P u, L g⟫_ℝ := by rw [hpairP]
    _ = ⟪u, g⟫_ℝ - ⟪L (P u), g⟫_ℝ := by rw [hpairL]
    _ = ⟪u - P u, g⟫_ℝ + ⟪P (u - L u), g⟫_ℝ := by
      simp only [map_sub, inner_sub_left]
      rw [hcomm]
      ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- A charged complementary detector supplies a charged Fourier-band
    defect or a charged non-solenoidal cutoff defect on the same window. -/
theorem solenoidalComplement_detector_work_split
    {K : Set V} (hK : IsCompact K) {a b δ : ℝ} (hab : a ≤ b)
    (U g : ℝ → Packet) (hU : ContinuousOn U (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let Q := (annularEuclideanSolenoidalBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    δ ≤ |∫ t in a..b, ⟪U t, g t - Q (g t)⟫_ℝ| →
      δ / 2 ≤ |∫ t in a..b, ⟪U t - P (U t), g t⟫_ℝ| ∨
      δ / 2 ≤ |∫ t in a..b, ⟪P (U t - L (U t)), g t⟫_ℝ| := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
    (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  intro P Q L hcharge
  have hoff : ContinuousOn (fun t => ⟪U t - P (U t), g t⟫_ℝ) (Icc a b) :=
    (hU.sub (P.continuous.comp_continuousOn hU)).inner hg
  have hgrad : ContinuousOn (fun t => ⟪P (U t - L (U t)), g t⟫_ℝ) (Icc a b) :=
    (P.continuous.comp_continuousOn (hU.sub (L.continuous.comp_continuousOn hU))).inner hg
  have heq : (∫ t in a..b, ⟪U t - P (U t), g t⟫_ℝ + ⟪P (U t - L (U t)), g t⟫_ℝ) =
      ∫ t in a..b, ⟪U t, g t - Q (g t)⟫_ℝ := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact (solenoidalComplement_detector_pairing_split hK (U t) (g t)).symm
  have hsum : δ ≤ |∫ t in a..b, ⟪U t - P (U t), g t⟫_ℝ + ⟪P (U t - L (U t)), g t⟫_ℝ| := by
    rw [heq]
    exact hcharge
  exact interval_work_sum_split (hoff.intervalIntegrable_of_Icc hab) (hgrad.intervalIntegrable_of_Icc hab) hsum

end NavierStokes
