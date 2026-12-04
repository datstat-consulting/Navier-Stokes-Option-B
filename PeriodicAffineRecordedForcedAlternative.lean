import PeriodicAffineConstructedForcedAlternative
import CutoffStateDetectorWork
import PeriodicAffineSolenoidalForcedAlternative
import AdjointGeneratorCutoffFormula
import HilbertForcedInvariantFamily
import PeriodicAffineNamedForcedDetectorAlternative
import AffineSolenoidalDetectorPairing
import PeriodicAffineMetricForcedNamedTransposition
import FixedTranspositionAlternative
import AffineSolenoidalGalerkinSections
import PeriodicAffineMetricDriftForcedContinuousBalance
import PeriodicAffineTailWorkContinuity
import PeriodicAffineMetricLeakageTime
import PeriodicAffineComplexDriftForcedContinuousBalance
import PeriodicAffineComplexDriftAdjointBalance
import AffineMetricProjectedLinearBalance
import AffineDualDriftWork

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096
set_option maxHeartbeats 15000000 in
/-- A recorded cutoff detector retains its charge when transposed through
    the constructed forced adjoint and the physical cutoff balance. -/
theorem SolvesOn.exists_periodicAffine_recordedSolenoidalForcedAlternative
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b))
    (Uref : ℝ → Packet)
    (hUref : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, Uref t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (g : ℝ → Packet) (hg : ContinuousOn g (Icc a b))
    (hgband : ∀ t ∈ Icc a b, g t ∈ annularEuclideanSolenoidalBand K)
    {δ generatorBound detectorBound : ℝ} (hδ : 0 < δ)
    (hgeneratorBound : 0 ≤ generatorBound) (hdetectorBound : 0 ≤ detectorBound)
    (hAinv : ∀ t ∈ Icc a b, ∀ v ∈ annularEuclideanSolenoidalBand K,
      (A t).adjoint v ∈ annularEuclideanSolenoidalBand K)
    (hAnorm : ∀ t ∈ Icc a b, ‖A t‖ ≤ generatorBound)
    (hgnorm : ∀ t ∈ Icc a b, ‖g t‖ ≤ detectorBound)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hbound : ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ D)
    (hdiv : ∀ t ∈ Icc a b, ∀ y,
      |schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t))) y| ≤ E)
    (Dop : ℝ → Packet →L[ℝ] Packet)
    (hDop : ∀ t ∈ Icc a b, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (Dop t v) : Packet) ξ =
        ((ν * (-affineMetricDiffusionSymbol (euclideanPressureFrame (F t)) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ)
    (hformula : letI : CompleteSpace (packetFourierBand K) :=
        (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      ∀ t ∈ Icc a b, ∀ v, (A t).adjoint v = Dop t v + P (L
        ((affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
          ((affineCompactBandDrift hK C (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
              (fun x => u (x, physicalTime scale origin t)))).adjoint (L (P v)) -
            (affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
              (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
                (center t)).comp (F t).toContinuousLinearMap)).adjoint (L (P v)))))) :
    let cap := 1 + Real.exp ((generatorBound + 1) * (b - a)) * (detectorBound * Real.sqrt (b - a))
    0 < cap ∧ ∃ z : ℝ → Packet,
      z b = 0 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, z t ∈ annularEuclideanSolenoidalBand K) ∧
      (∀ t ∈ Icc a b, ‖z t‖ ≤ cap) ∧
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      let w (t : ℝ) := L (z t)
      let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
      let clock := physicalTime scale origin
      let B := parabolicFrame (fun _ => scale) F
      let χS (x : Space) := χ (chart.symm x)
      let W := affineOneForm clock center B u
      let Vcut : Velocity := fun x => χS x.1 • W x
      let cutoffW (t : ℝ) (x : Space) := Vcut (x, t)
      let q (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, clock t))
      let Fprime (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
        (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)).comp
          (F t).toContinuousLinearMap
      let rem := periodicAffineLowCutoffNonDriftRemainder ν M scale origin F center χS u p
      let tail := periodicAffineLowCutoffNonDriftTail ν M scale origin F center χS u p
      letI : CompleteSpace (packetFourierBand K) :=
        (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      ∃ (U : ℝ → Packet) (Ψ Ψ' : V × ℝ → C³) (f : ℝ → 𝓢(V, C³)) (s : ℝ → Packet),
        ContinuousOn Ψ (univ ×ˢ Icc a b) ∧ ContinuousOn Ψ' (univ ×ˢ Icc a b) ∧
        (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (chart y, t))) ∧
        (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
        (∀ t ∈ Icc a b, (fun y => Ψ' (y, t)) =ᵐ[vol] (L ((A t).adjoint (z t) - g t) : V → C³)) ∧
        (∀ t ∈ Icc a b, U t = (f t).toLp 2 vol ∧ RepresentsFourierSobolev 1 (U t) (s t)) ∧
        (∀ t ∈ Icc a b, RepresentsFourierSobolev 2 (U t) (schwartzOrderTwoCoordinate (f t))) ∧
        ContinuousOn (fun t => ⟪U t, w t⟫_ℝ) (Icc a b) ∧
        let leak := affineMetricLeakageFamilyTrace P C G
          (fun t => affineFramePacketStretch (F t) (Fprime t))
          (fun t => affineCompactBandDrift hK C (q t)) U s (fun (_ : Unit) t => w t) q ()
        let source (t : ℝ) := ∫ y : V,
          dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (tail (chart y, t))
        ContinuousOn leak (Icc a b) ∧ ContinuousOn source (Icc a b) ∧
        ∀ r ∈ Ico a b,
          δ ≤ |∫ t in r..b, ⟪Uref t, g t⟫_ℝ| →
          (∃ φ : Packet, ‖φ‖ = 1 ∧ φ ∈ annularEuclideanSolenoidalBand K ∧
            δ / (2 * cap) ≤ |⟪Uref r, φ⟫_ℝ|) ∨
          δ / 4 ≤ |∫ t in r..b, leak t| ∨ δ / 4 ≤ |∫ t in r..b, source t| := by
  classical
  intro cap
  obtain ⟨hcap, z, hterm, hz, hzW, hzcap, U, Ψ, Ψ', f, scoord,
    hΨ, hΨ', hU, hrep, hrep', hrep1, hrep2, hcont, hleak, hsource, halt⟩ :=
    hu.exists_periodicAffine_constructedSolenoidalForcedAlternative hK hν hM hab scale F center
      hclock hchart χ hχ hc A hA g hg hgband hδ hgeneratorBound hdetectorBound hAinv hAnorm hgnorm
      C hC hD hE hbound hdiv Dop hDop hformula
  refine ⟨hcap, z, hterm, hz, hzW, hzcap, ?_⟩
  intro L w G clock B χS W Vcut cutoffW q Fprime rem tail
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  refine ⟨U, Ψ, Ψ', f, scoord, hΨ, hΨ', hU, hrep, hrep', hrep1, hrep2, hcont, hleak, hsource, ?_⟩
  intro r hr hcharge
  have hsub : uIcc r b ⊆ Icc a b := by
    rw [uIcc_of_le hr.2.le]
    exact Icc_subset_Icc_left hr.1
  let field (t : ℝ) (y : V) := complexAffineVelocity
    (χ y • affineOneForm (physicalTime scale origin) center
      (parabolicFrame (fun _ => scale) F) u (chart y, t))
  have hU' (t : ℝ) (ht : t ∈ uIcc r b) : (U t : V → C³) =ᵐ[vol] field t := by
    simpa only [field, Vcut, χS, W, clock, B, chart.symm_apply_apply] using hU t (hsub ht)
  have hpair := cutoffState_detectorWork_eq U Uref g field hU' (fun t ht => hUref t (hsub ht))
  have hcharge' : δ ≤ |∫ t in r..b, ⟪U t, g t⟫_ℝ| := by
    rw [hpair]
    exact hcharge
  rcases halt r hr hcharge' with ⟨φ, hφ, hφband, hhit⟩ | hleak' | hsource'
  · left
    have href : (Uref r : V → C³) =ᵐ[vol] field r := hUref r (hsub left_mem_uIcc)
    have heq : U r = Uref r := Lp.ext ((hU' r left_mem_uIcc).trans href.symm)
    refine ⟨φ, hφ, hφband, ?_⟩
    rwa [← heq]
  · exact Or.inr (Or.inl hleak')
  · exact Or.inr (Or.inr hsource')

end NavierStokes
