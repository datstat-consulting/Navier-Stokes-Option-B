import CompactTimeMetricLeakageFamilyBound
import CompactTimeRealAdjointBound
import PeriodicAffineMetricLeakageTime
import AffineDualMetricUniformDecay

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- A fixed regular affine chart has one leakage bound for every adjoint
    trajectory in a uniformly bounded family. -/
theorem SolvesOn.exists_periodicAffine_metricLeakage_family_bound
    {ι : Type*} {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet) (U s : ℝ → Packet) (z : ι → ℝ → Packet)
    (hU : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (hs : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t))
    {D Z : ℝ} (hcoeff : ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ D)
    (hzbound : ∀ i t, t ∈ Icc a b → ‖z i t‖ ≤ Z) :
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
    let w (i : ι) (t : ℝ) := L (z i t)
    ∃ R ≥ (1 : ℝ), ∀ i t, t ∈ Icc a b →
      |⟪S t (U t - G t (U t)), w i t⟫_ℝ + ⟪S t (G t (U t - P (U t))), w i t⟫_ℝ -
          ⟪U t - G t (U t), (drift t).adjoint (w i t)⟫_ℝ -
          ⟪G t (U t - P (U t)), (drift t).adjoint (w i t)⟫_ℝ -
          ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t) (s t - C (P (U t)))), w i t⟫_ℝ| ≤
        (R * R + R * R) * ((R + R * R) + R * (R + R * R)) +
          (R * ((9 * (2 * Real.pi) * R) * (R + R * (R * R)))) * R := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L G S q drift w
  have hUrep (t : ℝ) (ht : t ∈ Icc a b) : ∀ᵐ y ∂vol,
      U t y = complexAffineVelocity (χ (chart.symm (chart y)) •
        affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u (chart y, t)) := by
    simpa only [chart.symm_apply_apply] using hU t ht
  have hUc : ContinuousOn U (Icc a b) :=
    hu.continuousOn_periodicAffine_cutoff_L2 scale F center hclock hchart χ hχ.continuous hc U hUrep
  have hsc : ContinuousOn s (Icc a b) :=
    hu.continuousOn_periodicAffine_cutoff_representedOrderOne scale F center hclock hchart χ hχ hc U s hU hs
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
  let B (t : ℝ) := physicalBesselSchwartzDrift 1 le_rfl (q t)
  have hmul : Continuous (fun f : 𝓢(V, ℝ) => schwartzRealL2Multiplier f) :=
    continuous_schwartzRealL2Multiplier continuous_id
  have hB : ContinuousOn B (Icc a b) := by
    change ContinuousOn (fun t => ∑ i : Fin 3,
      (schwartzRealL2Multiplier (q t i)).comp
        (@physicalBesselDirectionalDerivative C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)
          1 le_rfl (EuclideanSpace.basisFun (Fin 3) ℝ i))) (Icc a b)
    exact continuousOn_finset_sum _ fun i _ =>
      (hmul.comp_continuousOn ((continuous_apply i).comp_continuousOn hq)).clm_comp continuousOn_const
  have hT : ContinuousOn drift (Icc a b) := by
    change ContinuousOn (fun t => P.comp (((B t).comp C).comp P)) (Icc a b)
    exact continuousOn_const.clm_comp ((hB.clm_comp continuousOn_const).clm_comp continuousOn_const)
  obtain ⟨A, _hA, hTbound⟩ :=
    exists_compactTime_realAdjoint_apply_bound isCompact_Icc drift hT
  have hw (i : ι) (t : ℝ) (ht : t ∈ Icc a b) : ‖w i t‖ ≤ Z := by
    have hL : ‖w i t‖ ≤ ‖z i t‖ := by
      simpa only [one_mul] using L.le_of_opNorm_le norm_affineEuclideanLeray_le_one (z i t)
    exact hL.trans (hzbound i t ht)
  exact exists_compactTime_affineMetric_leakage_family_bound isCompact_Icc P C G S drift U s w q
    hG hS hTbound hUc hsc hcoeff hw

end NavierStokes
