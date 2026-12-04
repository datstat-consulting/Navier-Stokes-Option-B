import PeriodicAffinePreselectedClippedDetectorBound
import AffineMetricCompactClassDetectorBound
import HilbertProjectedDetectorForcedFamily
import AffineSolenoidalGalerkinSections
import PeriodicAffineOrderZeroDetectorFamilyBound
import AffineDualMetricClippedFamily
import AffineMetricProjectedDetectorBound
import AffineMetricOrderZeroDetectorBound
import AffineMetricLeakageDetectorSplit
import PeriodicAffineMetricLeakageTime
import AffineMetricLeakageTime
import PeriodicAffineCutoffRepresentedOrderOne
import PeriodicLowCutoffChartContinuity
import AffinePeriodicStoppedInputs
import AffineLerayTimeContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- Common frame, jet, and drift bounds fix the same detector and forced
    adjoint caps for every chart and every admissible family of terminal tests. -/
theorem SolvesOn.exists_periodicAffine_forcedOrderZeroDetector_uniformClass_family
    {ι : Type*} {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet)
    {κ E : ℝ} (hκ : 0 ≤ κ) (hE : 0 ≤ E)
    (hframe : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ E)
    {jet driftBound : ℝ} (hjet : 0 ≤ jet) (hdriftBound : 0 ≤ driftBound)
    (hFprime : ∀ t ∈ Icc a b, ‖((scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap)‖ ≤ jet)
    (hρbound : ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ driftBound)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b))
    (hAinv : ∀ t ∈ Icc a b, ∀ x ∈ annularEuclideanSolenoidalBand K,
      (A t).adjoint x ∈ annularEuclideanSolenoidalBand K)
    {generatorBound : ℝ} (hgen : 0 ≤ generatorBound)
    (hAnorm : ∀ t ∈ Icc a b, ‖A t‖ ≤ generatorBound) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap)
    let q (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun x => u (x, physicalTime scale origin t))
    let drift (t : ℝ) := affineCompactBandDrift hK C (q t)
    let c := ‖complexAffineOperator‖ * ‖spatialTranspose‖
    let Z := 1 + (c * E) ^ 2
    let η := ((‖complexAffineOperator‖ * ((‖spatialTranspose‖ * jet) * (‖spatialTranspose‖ * E)) +
      (9 * (2 * Real.pi) * driftBound) * ‖C‖) * (1 + (c * E) * (c * E))) * Z
    ∀ (τ : ι → ℝ) (z : ι → ℝ → Packet) (φ : ι → Packet),
      (∀ i, τ i ∈ Icc a b) → (∀ i, ‖φ i‖ ≤ 1) →
      (∀ i, ContinuousOn (z i) (Icc a (τ i))) →
      (∀ i t, t ∈ Icc a (τ i) → ‖affineFramePacketDualMetric (F t) (z i t)‖ ≤
        Real.exp (-κ * (τ i - t)) * ‖affineFramePacketDualMetric (F (τ i)) (φ i)‖) →
      let zclip (i : ι) (t : ℝ) := z i (min t (τ i))
      let w (i : ι) (t : ℝ) := L (zclip i t)
      let g := affineMetricOrderZeroLeakageDetector P G S drift w
      (∀ i, ContinuousOn (g i) (Icc a b)) ∧
      (∀ i t, t ∈ Icc a b → ‖g i t‖ ≤ η) ∧
      ∀ (σ : ι → ℝ), (∀ i, σ i ∈ Icc a b) →
      let Cforce := 1 + Real.exp ((generatorBound + 1) * (b - a)) * (η * Real.sqrt (b - a))
      letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
        (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
      let Q := (annularEuclideanSolenoidalBand K).starProjection
      0 < Cforce ∧ ∃ v : ι → ℝ → Packet,
        (∀ i, v i (σ i) = 0) ∧
        (∀ i t, t ∈ Icc a (σ i) → HasDerivWithinAt (v i)
          ((A t).adjoint (v i t) - Q (g i t)) (Icc a (σ i)) t) ∧
        (∀ i t, t ∈ Icc a (σ i) → v i t ∈ annularEuclideanSolenoidalBand K) ∧
        ∀ i t, t ∈ Icc a (σ i) → ‖v i t‖ ≤ Cforce := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L G S q drift c Z η
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hη : 0 ≤ η := by dsimp only [η, Z, c]; positivity
  obtain ⟨_η', _hη', hpre⟩ := hu.exists_periodicAffine_clippedDetector_preselected_bound (ι := ι)
    hK hν hM hab scale F center hclock hchart χ hχ hc C hκ hE hframe
  intro τ z φ hτ hφ hz hdecay zclip w g
  obtain ⟨hgc, _hgb⟩ := hpre τ z φ hτ hφ hz hdecay
  have hclip := affineDualMetric_clipped_family_uniform_bound hκ hE F τ z φ hτ hφ hframe hz hdecay
  have hw (i : ι) (t : ℝ) (ht : t ∈ Icc a b) : ‖w i t‖ ≤ Z := by
    have h : ‖w i t‖ ≤ ‖zclip i t‖ := by
      simpa only [one_mul] using L.le_of_opNorm_le norm_affineEuclideanLeray_le_one (zclip i t)
    exact h.trans (hclip.2.2 i t ht)
  have hgb : ∀ i t, t ∈ Icc a b → ‖g i t‖ ≤ η := by
    exact affineMetricOrderZeroDetector_compactClass_bound hK F
      (fun t => (scale : ℝ)⁻¹ ^ 2 •
        (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
          (center t)).comp (F t).toContinuousLinearMap) q C hE hE hjet hdriftBound hZ
      (fun t ht => (hframe t ht).1) (fun t ht => (hframe t ht).2) hFprime hρbound w hw
  refine ⟨hgc, hgb, ?_⟩
  intro σ hσ
  let W := annularEuclideanSolenoidalBand K
  letI : CompleteSpace W := (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  exact exists_projectedDetector_forcedAdjoint_family hab hgen hη W A hA hAinv hAnorm σ hσ g hgc hgb

end NavierStokes
