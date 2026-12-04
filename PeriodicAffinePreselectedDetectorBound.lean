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
/-- One regular cutoff chart supplies a single order-zero detector bound
    for every member of a uniformly bounded adjoint family. -/
theorem SolvesOn.exists_periodicAffine_orderZeroDetector_preselected_bound
    {ι : Type*} {K : Set V} (hK : IsCompact K) {T ν M origin a b Z : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet) (hZ : 0 ≤ Z) :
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
    ∃ η ≥ (0 : ℝ), ∀ z : ι → ℝ → Packet,
      (∀ i, ContinuousOn (z i) (Icc a b)) →
      (∀ i t, t ∈ Icc a b → ‖z i t‖ ≤ Z) →
      let w (i : ι) (t : ℝ) := L (z i t)
      let g := affineMetricOrderZeroLeakageDetector P G S drift w
      (∀ i, ContinuousOn (g i) (Icc a b)) ∧
        ∀ i t, t ∈ Icc a b → ‖g i t‖ ≤ η := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L G S q drift
  obtain ⟨_hFderiv, hF, hFinv, hFprime, _hAinv⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν hM hab scale center F hclock hchart
  have hG : ContinuousOn G (Icc a b) := continuousOn_affineFramePhysicalLeray F hF hFinv
  have hS : ContinuousOn S (Icc a b) := by
    exact affineMatrixLpLift.continuous.comp_continuousOn
      (complexAffineOperator.continuous.comp_continuousOn
        ((spatialTranspose.continuous.comp_continuousOn hFprime).clm_comp
          (spatialTranspose.continuous.comp_continuousOn hFinv)))
  have hq : ContinuousOn q (Icc a b) :=
    hu.periodicLowFrequencyChart_cutoffTaylor_continuousOn hν hM hab scale center F hclock hchart χ hχ hc
  let R (t : ℝ) := physicalBesselSchwartzDrift 1 le_rfl (q t)
  have hmul : Continuous (fun a : 𝓢(V, ℝ) => schwartzRealL2Multiplier a) :=
    continuous_schwartzRealL2Multiplier continuous_id
  have hR : ContinuousOn R (Icc a b) := by
    change ContinuousOn (fun t => ∑ i : Fin 3,
      (schwartzRealL2Multiplier (q t i)).comp
        (@physicalBesselDirectionalDerivative C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)
          1 le_rfl (EuclideanSpace.basisFun (Fin 3) ℝ i))) (Icc a b)
    exact continuousOn_finset_sum _ fun i _ =>
      (hmul.comp_continuousOn ((continuous_apply i).comp_continuousOn hq)).clm_comp continuousOn_const
  have hT : ContinuousOn drift (Icc a b) := by
    change ContinuousOn (fun t => P.comp (((R t).comp C).comp P)) (Icc a b)
    exact continuousOn_const.clm_comp ((hR.clm_comp continuousOn_const).clm_comp continuousOn_const)
  obtain ⟨BG, hBG⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  obtain ⟨BS, hBS⟩ := isCompact_Icc.exists_bound_of_continuousOn hS
  obtain ⟨BT, hBT⟩ := isCompact_Icc.exists_bound_of_continuousOn hT
  let G₀ := max 0 BG
  let S₀ := max 0 BS
  let T₀ := max 0 BT
  let η : ℝ := ((S₀ + T₀) * (1 + G₀)) * Z
  have hG₀ : 0 ≤ G₀ := le_max_left _ _
  have hS₀ : 0 ≤ S₀ := le_max_left _ _
  have hT₀ : 0 ≤ T₀ := le_max_left _ _
  have hη : 0 ≤ η := by dsimp only [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro z hz hzbound w g
  have hw : ∀ i, ContinuousOn (w i) (Icc a b) :=
    fun i => L.continuous.comp_continuousOn (hz i)
  have hwbound (i : ι) (t : ℝ) (ht : t ∈ Icc a b) : ‖w i t‖ ≤ Z := by
    have h : ‖w i t‖ ≤ ‖z i t‖ := by
      simpa only [one_mul] using L.le_of_opNorm_le norm_affineEuclideanLeray_le_one (z i t)
    exact h.trans (hzbound i t ht)
  refine ⟨continuousOn_affineMetricOrderZeroLeakageDetector P G S drift w hG hS hT hw, ?_⟩
  simpa only [η, g] using affineMetricOrderZeroLeakageDetector_contractive_uniform_bound hG₀ hS₀ hT₀ hZ P
    (packetFourierBand K).starProjection_norm_le G S drift w
    (fun t ht => (hBG t ht).trans (le_max_right _ _))
    (fun t ht => (hBS t ht).trans (le_max_right _ _))
    (fun t ht => (hBT t ht).trans (le_max_right _ _)) hwbound

end NavierStokes
