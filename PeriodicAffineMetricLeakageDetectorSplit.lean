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

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000 in
/-- The actual periodic cutoff produces continuous affine and off-band
    leakage against every continuous annular adjoint trajectory. -/
theorem SolvesOn.periodicAffine_metricLeakage_projectedDetector_split
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet) (U s z : ℝ → Packet)
    (hU : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (hs : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t))
    (hz : ContinuousOn z (Icc a b))
    (W : Submodule ℝ Packet) [W.HasOrthogonalProjection] {δ : ℝ} :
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
    let w (t : ℝ) := L (z t)
    let wf (_ : Unit) (t : ℝ) := w t
    let leak := affineMetricLeakageFamilyTrace P C G S drift U s wf q ()
    let g := affineMetricOrderZeroLeakageDetector P G S drift wf ()
    let gp (t : ℝ) := W.starProjection (g t)
    let comm (t : ℝ) := ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t)
      (s t - C (P (U t)))), w t⟫_ℝ
    δ ≤ |∫ t in a..b, leak t| →
    ContinuousOn g (Icc a b) ∧ ContinuousOn gp (Icc a b) ∧
      (∀ t, gp t ∈ W ∧ ‖gp t‖ ≤ ‖g t‖) ∧ ContinuousOn comm (Icc a b) ∧
      (δ / 4 ≤ |∫ t in a..b, ⟪U t, gp t⟫_ℝ| ∨
       δ / 4 ≤ |∫ t in a..b, ⟪U t, g t - gp t⟫_ℝ| ∨
       δ / 2 ≤ |∫ t in a..b, comm t|) := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L G S q drift w wf leak g gp comm hcharge
  have hUrep (t : ℝ) (ht : t ∈ Icc a b) : ∀ᵐ y ∂vol,
      U t y = complexAffineVelocity (χ (chart.symm (chart y)) •
        affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u (chart y, t)) := by
    simpa only [chart.symm_apply_apply] using hU t ht
  have hUc : ContinuousOn U (Icc a b) :=
    hu.continuousOn_periodicAffine_cutoff_L2 scale F center hclock hchart χ hχ.continuous hc U hUrep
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
  have hw : ContinuousOn w (Icc a b) := L.continuous.comp_continuousOn hz
  have hleak : ContinuousOn leak (Icc a b) :=
    hu.continuousOn_periodicAffine_metricDrift_leakage hK hν hM hab scale F center hclock hchart
      χ hχ hc C U s z hU hs hz
  exact affineMetricLeakage_projectedDetector_work_split hab W P C G S drift U s wf q
    hG hS hT hUc (fun _ => hw) () hleak hcharge

end NavierStokes
