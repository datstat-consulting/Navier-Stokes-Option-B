import PeriodicAffinePressureFreeWorkContinuity
import PeriodicAffineNonDriftDiffusionSplit
import PeriodicAffineMetricLeakageTime
import PeriodicAffineComplexCutoffSourceSplit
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
set_option maxHeartbeats 12000000 in
theorem SolvesOn.continuousOn_periodicAffine_metricDrift_source_and_leakage
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b)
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
    (Ψ Ψ' : V × ℝ → C³)
    (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b)) (hΨ' : ContinuousOn Ψ' (univ ×ˢ Icc a b)) :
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
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let Vcut : Velocity := fun x => χS x.1 • W x
    let N := periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p
    let tail := periodicAffineLowCutoffNonDriftTail ν M scale origin F center χS u p
    let source (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (tail (chart y, t))
    let raw (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (chart y, t)) +
      dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (N (chart y, t))
    let leak := (fun t =>
      ⟪S t (U t - G t (U t)), w t⟫_ℝ + ⟪S t (G t (U t - P (U t))), w t⟫_ℝ -
      ⟪U t - G t (U t), (drift t).adjoint (w t)⟫_ℝ -
      ⟪G t (U t - P (U t)), (drift t).adjoint (w t)⟫_ℝ -
      ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t) (s t - C (P (U t)))), w t⟫_ℝ)
    (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) →
    (∀ t ∈ Icc a b, raw t = source t + leak t) →
    ContinuousOn source (Icc a b) ∧ ContinuousOn leak (Icc a b) := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L G S q drift w χS W Vcut N tail source raw leak hrep hpoint
  have hLeak : ContinuousOn leak (Icc a b) :=
    hu.continuousOn_periodicAffine_metricDrift_leakage hK hν hM hab.le scale F center hclock hchart
      χ hχ hc C U s z hU hs hz
  have hΨreal : ContinuousOn (fun q : V × ℝ => complexPacketRealVelocity (Ψ q)) (univ ×ˢ Icc a b) :=
    complexPacketRealVelocity.continuous.comp_continuousOn hΨ
  have hΨ'real : ContinuousOn (fun q : V × ℝ => complexPacketRealVelocity (Ψ' q)) (univ ×ˢ Icc a b) :=
    complexPacketRealVelocity.continuous.comp_continuousOn hΨ'
  have hpressure (t : ℝ) (ht : t ∈ Icc a b) :
      let Q : Pressure := fun x => χ (chart.symm x.1) *
        affinePressure (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) p x
      Integrable (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (spatialPressureGradient Q (chart y, t))) ∧
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (spatialPressureGradient Q (chart y, t))) = 0 := by
    have hfixed : L (w t) = w t := affinePhysicalLeray_idempotent _ (z t)
    have hsol : ∀ᵐ y ∂vol, (G t).adjoint (w t) y = Ψ (y, t) := by
      rw [affinePhysicalLeray_adjoint_eq_self_of_euclidean _ _ hfixed]
      exact (hrep t ht).symm
    exact hu.integrable_and_integral_periodicCutoffPressure_complexAdjoint_zero
      scale center F (hclock ht) χ hχ hc (fun y => Ψ (y, t)) (w t) hsol
  have hRaw : ContinuousOn raw (Icc a b) :=
    hu.continuousOn_periodicAffineLowCutoffPressureFree_testWork hν hM hab scale
      F center hclock hchart χ hχ hc (fun q => complexPacketRealVelocity (Ψ q))
      (fun q => complexPacketRealVelocity (Ψ' q)) hΨreal hΨ'real hpressure
  have hSource : ContinuousOn source (Icc a b) := by
    apply (hRaw.sub hLeak).congr
    intro t ht
    have h := hpoint t ht
    linarith only [h]
  exact ⟨hSource, hLeak⟩

end NavierStokes
