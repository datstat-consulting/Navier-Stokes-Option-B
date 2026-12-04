import PeriodicAffineShortWindowTailParent
import PeriodicAffineRecordedForcedAlternative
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
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology Classical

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
/-- A recorded detector yields an endpoint packet, charged residual work,
    or a registered strict parent on a short parabolic window. The
    two-subfloor budget permits an unrestricted physical source registry. -/
theorem SolvesOn.exists_periodicAffine_recordedForced_shortWindow_parent_or_residual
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
                (center t)).comp (F t).toContinuousLinearMap)).adjoint (L (P v))))))
    {R₀ Eframe sourceC reset bound current horizon level : ℝ}
    (hR₀ : 0 ≤ R₀) (hball : K ⊆ Metric.closedBall (0 : V) R₀) (hEframe : 0 ≤ Eframe)
    (hsourceC : 0 ≤ sourceC) (hsourceBound : CutoffAdjointHighSourceBound K Eframe χ sourceC)
    (hscale : 1 ≤ (scale : ℝ))
    (hFc : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b))
    (hFic : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b))
    (hframes : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ Eframe ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ Eframe)
    (hdet : ∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    (hcenter : ContinuousOn center (Icc a b)) (corner : ℝ → Space)
    (hcore : ∀ t ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
      affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)})
    (hmean : ∀ t ∈ Icc a b, velocityFourierCoeff
      (fun x => u (x, physicalTime scale origin t)) 0 = 0)
    (hreset : 0 ≤ reset) (hcurrent : physicalTime scale origin b ≤ current)
    (hhorizon : physicalTime scale origin b ≤ horizon) (hboundpos : 0 < bound)
    (hsourceBudget : let cap := 1 + Real.exp ((generatorBound + 1) * (b - a)) *
        (detectorBound * Real.sqrt (b - a))
      sourceC * (cap ^ 2 * (b - a)) ≤ bound ^ 2)
    (hshort : (cellEnergy 0 u₀) ^ 2 / (4096 : ℝ) ^ 2 * (b - a) <
      (((δ / 4) / 2) / (4 * bound)) ^ 2 / 2)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (hevents : ∀ x ∈ events, ∀ n ∈ ownershipInputClusterModes x.1,
      RecurrentBlockBandExit.heatInputFloor (scale : ℝ) ≤ frequencyMagnitude n)
    (hregistry : UnrestrictedPhysicalL2SourceCoverage hu horizon ((δ / 4) / 2) bound J)
    (hresolution : RegisteredHighWindowResolution (reset := reset) (scale := (scale : ℝ))
      (d := (((δ / 4) / 2) / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current) :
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
        let shell (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
          (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))
        ∀ r ∈ Ico a b, reset ≤ physicalTime scale origin r →
          δ ≤ |∫ t in r..b, ⟪Uref t, g t⟫_ℝ| →
          (∃ φ : Packet, ‖φ‖ = 1 ∧ φ ∈ annularEuclideanSolenoidalBand K ∧
            δ / (2 * cap) ≤ |⟪Uref r, φ⟫_ℝ|) ∨
          δ / 4 ≤ |∫ t in r..b, leak t| ∨
          (δ / 4) / 2 ≤ |∫ t in r..b, shell t| ∨
          ∃ packets : Finset OwnershipInteractionPacketIndex,
            (∀ j ∈ packets, j.2 ∈ J) ∧
            (((δ / 4) / 2) / (4 * bound)) ^ 2 ≤
              affineBundleChargeSq hu (physicalTime scale origin r) (physicalTime scale origin b) packets ∧
            ∃ second : Bool, ∃ Psub ⊆ packets,
              (((δ / 4) / 2) / (4 * bound)) ^ 2 / 4 ≤
                affineBundleChargeSq hu (physicalTime scale origin r) (physicalTime scale origin b) Psub ∧
              ∃ x ∈ events, x ∈ active ∧ x.1 = Psub.image (fun j => if second then j.2.2 else j.2.1) ∧
                AffineStrictParentAtLevel hu reset (physicalTime scale origin b) level x ∧
                ∀ n ∈ ownershipInputClusterModes x.1,
                  RecurrentBlockBandExit.heatInputFloor (scale : ℝ) ≤ frequencyMagnitude n := by
  classical
  intro cap
  obtain ⟨hcap, z, hterm, hz, hzW, hzcap, U, Ψ, Ψ', f, scoord,
    hΨ, hΨ', hU, hrep, hrep', hrep1, hrep2, hcont, hleak, hsource, halt⟩ :=
    hu.exists_periodicAffine_recordedSolenoidalForcedAlternative hK hν hM hab scale F center
      hclock hchart χ hχ hc A hA Uref hUref g hg hgband hδ hgeneratorBound hdetectorBound hAinv hAnorm hgnorm
      C hC hD hE hbound hdiv Dop hDop hformula
  refine ⟨hcap, z, hterm, hz, hzW, hzcap, ?_⟩
  intro L w G clock B χS W Vcut cutoffW q Fprime rem tail
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  refine ⟨U, Ψ, Ψ', f, scoord, hΨ, hΨ', hU, hrep, hrep', hrep1, hrep2, hcont, hleak, hsource, ?_⟩
  intro shell r hr hresetWindow hcharge
  rcases halt r hr hcharge with hp | hl | ht
  · exact Or.inl hp
  · exact Or.inr (Or.inl hl)
  · have hzcont : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
    have hwork : δ / 4 ≤ |∫ t in Ioc r b, ∫ y : V,
        dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
          (periodicAffineLowCutoffNonDriftTail ν M scale origin F center
            (fun x => χ (chart.symm x)) u p (chart y, t))| := by
      simpa only [intervalIntegral.integral_of_le hr.2.le] using ht
    have hzband (t : ℝ) (ht : t ∈ Icc a b) : z t ∈ packetFourierBand K :=
      (mem_annularEuclideanSolenoidalBand.mp (hzW t ht)).1
    have hrepz (t : ℝ) (ht : t ∈ Icc a b) :
        (fun y => Ψ (y, t)) =ᵐ[vol] (z t : V → C³) := by
      have hfixed := (mem_annularEuclideanSolenoidalBand.mp (hzW t ht)).2
      simpa only [w, L, hfixed] using hrep t ht
    have hroute := hu.cutoffAdjoint_shortWindow_tailWork_parent_or_shell hK hR₀ hball hEframe hν hM
      χ hχ hc sourceC hsourceC hsourceBound scale hscale ⟨hr.1, hr.2.le⟩ ⟨hab.le, le_rfl⟩ hr.2
      F hFc hFic hframes hdet center hcenter corner hcore hclock hchart hmean
      z hzband Ψ hΨ hrepz hzcont hcap.le (sub_nonneg.mpr hab.le) le_rfl hzcap hreset hresetWindow
      hcurrent hhorizon (by positivity : 0 < δ / 4) hwork bound hboundpos hsourceBudget J events active
      hregistry hresolution hshort
    rcases hroute with hs | hparent
    · exact Or.inr (Or.inr (Or.inl (by simpa only [intervalIntegral.integral_of_le hr.2.le] using hs)))
    · obtain ⟨packets, hpackets, hmass, second, Psub, hPsub, hsubmass, x, hx, hactive, hxid, hstrict⟩ := hparent
      exact Or.inr (Or.inr (Or.inr ⟨packets, hpackets, hmass, second, Psub, hPsub, hsubmass,
        x, hx, hactive, hxid, hstrict, hevents x hx⟩))

end NavierStokes

