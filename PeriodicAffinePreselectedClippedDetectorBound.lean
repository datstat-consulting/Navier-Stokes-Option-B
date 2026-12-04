import PeriodicAffinePreselectedDetectorBound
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
local notation "MatrixMap" => (C³ →L[ℂ] C³)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- One regular cutoff chart supplies a single order-zero detector bound
    for every member of a uniformly bounded adjoint family. -/
theorem SolvesOn.exists_periodicAffine_clippedDetector_preselected_bound
    {ι : Type*} {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet) {κ E : ℝ} (hκ : 0 ≤ κ) (hE : 0 ≤ E)
    (hframe : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ E) :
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
    ∃ η ≥ (0 : ℝ), ∀ (τ : ι → ℝ) (z : ι → ℝ → Packet) (φ : ι → Packet),
      (∀ i, τ i ∈ Icc a b) → (∀ i, ‖φ i‖ ≤ 1) →
      (∀ i, ContinuousOn (z i) (Icc a (τ i))) →
      (∀ i t, t ∈ Icc a (τ i) → ‖affineFramePacketDualMetric (F t) (z i t)‖ ≤
        Real.exp (-κ * (τ i - t)) * ‖affineFramePacketDualMetric (F (τ i)) (φ i)‖) →
      let w (i : ι) (t : ℝ) := L (z i (min t (τ i)))
      let g := affineMetricOrderZeroLeakageDetector P G S drift w
      (∀ i, ContinuousOn (g i) (Icc a b)) ∧
        ∀ i t, t ∈ Icc a b → ‖g i t‖ ≤ η := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L G S q drift
  let Z := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  obtain ⟨η, hη, hpre⟩ := hu.exists_periodicAffine_orderZeroDetector_preselected_bound (ι := ι)
    hK hν hM hab scale F center hclock hchart χ hχ hc C hZ
  refine ⟨η, hη, ?_⟩
  intro τ z φ hτ hφ hz hdecay w g
  have hclip := affineDualMetric_clipped_family_uniform_bound hκ hE F τ z φ hτ hφ hframe hz hdecay
  exact hpre (fun i t => z i (min t (τ i))) hclip.2.1 hclip.2.2

end NavierStokes
