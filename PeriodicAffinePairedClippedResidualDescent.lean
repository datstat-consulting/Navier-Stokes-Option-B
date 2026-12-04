import PeriodicAffinePairedClippedResidualEvents
import PairedResidualStrictDescent
import PeriodicAffinePairedWindowResidualRegistries
import AffineDualMetricClippedFamily
import FamilyWindowPairedRegistryToEvents
import AffineDualMetricFamilyUniformBound
import PeriodicLowCutoffUniformChartCoefficients
import PeriodicAffineShellWorkFamilyBound
import FamilyWindowParentOrRegisteredResidual
import PeriodicAffineMetricLeakageFamilyContinuity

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- A finite physical shell/leakage registry supports progressive
    reductions that retain both detector charges on every strict step. -/
theorem SolvesOn.exists_periodicAffine_pairedClippedWindow_residual_descent
    {ι : Type*} {K : Set V} (hK : IsCompact K) {T ν M origin a b frontier : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (hfrontier : 0 < frontier)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet) (U s : ℝ → Packet) (τ : ι → ℝ) (z : ι → ℝ → Packet)
    (hU : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (hs : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t))
    {D κ E : ℝ} (hκ : 0 ≤ κ) (hE : 0 ≤ E)
    (hcoeff : ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ D)
    (hframe : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ E)
    (φ : ι → Packet) (hφ : ∀ i, ‖φ i‖ ≤ 1) (hτ : ∀ i, τ i ∈ Icc a b)
    (hz : ∀ i, ContinuousOn (z i) (Icc a (τ i)))
    (hdecay : ∀ i t, t ∈ Icc a (τ i) → ‖affineFramePacketDualMetric (F t) (z i t)‖ ≤
      Real.exp (-κ * (τ i - t)) * ‖affineFramePacketDualMetric (F (τ i)) (φ i)‖)
    (parent : ι → ℝ → ℝ → Prop) :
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
    let zclip (i : ι) (t : ℝ) := z i (min t (τ i))
    let w (i : ι) (t : ℝ) := L (zclip i t)
    let Ψ (i : ι) (v : V × ℝ) := (w i v.2 : V → C³) v.1
    let χS (x : Space) := χ (chart.symm x)
    let shell (i : ι) (t : ℝ) := ∫ y : V,
      dotVelocity (complexPacketRealVelocity (Ψ i (y, t)))
        (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))
    let leak := affineMetricLeakageFamilyTrace P C G S drift U s w q
    ∃ events : Finset (Bool × ι × ℝ × ℝ),
      (∀ j r t, r ∈ Icc a b → t ∈ Icc r b → r < t →
        (parent j r t ∨ frontier / 4 ≤ |∫ q in r..t, shell j q + leak j q|) →
        parent j r t ∨ ∃ e ∈ events, e.2.2.2 ∈ Ioo r t ∧
          ((e.1 = false ∧ frontier / 64 ≤ |∫ q in r..e.2.2.2, shell e.2.1 q| ∧
            frontier / 64 ≤ |∫ q in r..e.2.2.2, shell j q|) ∨
           (e.1 = true ∧ frontier / 64 ≤ |∫ q in r..e.2.2.2, leak e.2.1 q| ∧
            frontier / 64 ≤ |∫ q in r..e.2.2.2, leak j q|))) ∧
      ∀ terminal : (Bool × ι × ℝ × ℝ) → Prop,
        (∀ x ∈ events, ¬ terminal x → ∃ j r,
          r ∈ Icc a b ∧ x.2.2.2 ∈ Icc r b ∧ r < x.2.2.2 ∧
          ¬ parent j r x.2.2.2 ∧
          frontier / 4 ≤ |∫ q in r..x.2.2.2, shell j q + leak j q|) →
        ∀ root ∈ events, ∃ n ≤ events.card, StrictLabelReduction
          (PairedResidualStep (a := a) (b := b) (frontier := frontier) parent shell leak events) terminal n root := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L G S q drift zclip w Ψ χS shell leak
  obtain ⟨events, hregistry⟩ := hu.exists_periodicAffine_pairedClippedWindow_residual_events
    hK hν hM hab hfrontier scale F center hclock hchart χ hχ hc C U s τ z hU hs
    hκ hE hcoeff hframe φ hφ hτ hz hdecay parent
  refine ⟨events, hregistry, ?_⟩
  intro terminal hprogress root hroot
  exact finite_pairedResidual_descent parent shell leak events hregistry terminal hprogress hroot

end NavierStokes
