import PeriodicAffineRecordedForcedParent
import VectorAntiWickComponentTail
import ExpandingCollarTailComponents
import PeriodicAffineSolenoidalTailParentOrShell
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
/-- A recorded detector yields a vector collar pairing, a componentwise
    spatial or frequency escape, residual work, or an above-floor parent. -/
theorem SolvesOn.exists_periodicAffine_recordedVectorForced_escape_or_parent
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
    {R₀ Eframe sourceC rootScale reset bound current horizon level : ℝ}
    (hR₀ : 0 ≤ R₀) (hball : K ⊆ Metric.closedBall (0 : V) R₀) (hEframe : 0 ≤ Eframe)
    (hsourceC : 0 ≤ sourceC) (hsourceBound : CutoffAdjointHighSourceBound K Eframe χ sourceC)
    (hscale : 1 ≤ (scale : ℝ))
    (hfloor : 0 < RecurrentBlockBandExit.heatInputFloor rootScale)
    (hlower : 4 * RecurrentBlockBandExit.heatInputFloor rootScale ≤ M)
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
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (hevents : ∀ x ∈ events, ∀ n ∈ ownershipInputClusterModes x.1,
      RecurrentBlockBandExit.heatInputFloor rootScale ≤ frequencyMagnitude n)
    (hregistry : HighFirstInputPhysicalL2SourceCoverage hu horizon ((δ / 4) / 2) bound J)
    (hresolution : RegisteredHighWindowResolution (reset := reset) (scale := rootScale)
      (d := (((δ / 4) / 2) / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current)
    (window : 𝓢(V, ℂ)) (hwindow : (∫⁻ y : V, ‖window y‖ₑ ^ (2 : ℕ)) = 1) (m : ℕ) :
    let mask := expandingAntiWickMask (E := V) m
    let core := expandingAntiWickCollar (E := V) m
    let hmask := measurable_expandingAntiWickMask (E := V) m
    let hmaskBound : ∀ x, |mask x| ≤ 1 := fun x => by
      rw [abs_of_nonneg (expandingAntiWickMask_mem_Icc m x).1]
      exact (expandingAntiWickMask_mem_Icc m x).2
    let phaseMeasure := (volume : Measure V).prod (volume : Measure V)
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
            ‖vectorShortTimeAntiWick window hwindow mask hmask hmaskBound φ‖ ≤ 1 ∧
            (δ / (2 * cap)) / 2 ≤ |⟪Uref r, vectorShortTimeAntiWick window hwindow mask hmask hmaskBound φ⟫_ℝ|) ∨
          (∃ i : Fin 3, ((((δ / (2 * cap)) / 2) ^ 2) / 3) / 3 ≤
            ∫ x in {x : V × V | antiWickMaskRadius m < ‖x.1‖},
              ‖shortTimeFourierIsometry window hwindow (vectorL2Coordinates vol (Uref r) i) x‖ ^ 2 ∂phaseMeasure) ∨
          (∃ i : Fin 3, ((((δ / (2 * cap)) / 2) ^ 2) / 3) / 3 ≤
            ∫ x in {x : V × V | ‖x.2‖ < (antiWickMaskRadius m)⁻¹},
              ‖shortTimeFourierIsometry window hwindow (vectorL2Coordinates vol (Uref r) i) x‖ ^ 2 ∂phaseMeasure) ∨
          (∃ i : Fin 3, ((((δ / (2 * cap)) / 2) ^ 2) / 3) / 3 ≤
            ∫ x in {x : V × V | antiWickMaskRadius m < ‖x.2‖},
              ‖shortTimeFourierIsometry window hwindow (vectorL2Coordinates vol (Uref r) i) x‖ ^ 2 ∂phaseMeasure) ∨
          δ / 4 ≤ |∫ t in r..b, leak t| ∨
          (δ / 4) / 2 ≤ |∫ t in r..b, shell t| ∨
          ∃ packets : Finset OwnershipInteractionPacketIndex,
            (∀ j ∈ packets, j.2 ∈ J ∧
              ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.1) ∧
            (((δ / 4) / 2) / (4 * bound)) ^ 2 ≤
              affineBundleChargeSq hu (physicalTime scale origin r) (physicalTime scale origin b) packets ∧
            ∃ second : Bool, ∃ Psub ⊆ packets,
              (((δ / 4) / 2) / (4 * bound)) ^ 2 / 4 ≤
                affineBundleChargeSq hu (physicalTime scale origin r) (physicalTime scale origin b) Psub ∧
              ∃ x ∈ events, x ∈ active ∧ x.1 = Psub.image (fun j => if second then j.2.2 else j.2.1) ∧
                AffineStrictParentAtLevel hu reset (physicalTime scale origin b) level x ∧
                ∀ n ∈ ownershipInputClusterModes x.1,
                  RecurrentBlockBandExit.heatInputFloor rootScale ≤ frequencyMagnitude n := by
  classical
  intro mask core hmask hmaskBound phaseMeasure cap
  obtain ⟨hcap, z, hterm, hz, hzW, hzcap, U, Ψ, Ψ', f, scoord,
    hΨ, hΨ', hU, hrep, hrep', hrep1, hrep2, hcont, hleak, hsource, halt⟩ :=
    hu.exists_periodicAffine_recordedForced_parent_or_residual hK hν hM hab scale F center
      hclock hchart χ hχ hc A hA Uref hUref g hg hgband hδ hgeneratorBound hdetectorBound hAinv hAnorm hgnorm
      C hC hD hE hbound hdiv Dop hDop hformula hR₀ hball hEframe hsourceC hsourceBound hscale hfloor hlower
      hFc hFic hframes hdet hcenter corner hcore hmean hreset hcurrent hhorizon hboundpos hsourceBudget
      J events active hevents hregistry hresolution
  refine ⟨hcap, z, hterm, hz, hzW, hzcap, ?_⟩
  intro L w G clock B χS W Vcut cutoffW q Fprime rem tail
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  refine ⟨U, Ψ, Ψ', f, scoord, hΨ, hΨ', hU, hrep, hrep', hrep1, hrep2, hcont, hleak, hsource, ?_⟩
  intro shell r hr hresetWindow hcharge
  rcases halt r hr hresetWindow hcharge with ⟨φ, hφ, hφband, hhit⟩ | hl | hs | hp
  · have hmaskPos (x : V × V) : 0 ≤ mask x := (expandingAntiWickMask_mem_Icc m x).1
    have hcorePhase : MeasurableSet core := (isClosed_expandingAntiWickCollar m).measurableSet
    have hplateau (x : V × V) (hx : x ∈ core) : mask x = 1 :=
      expandingAntiWickMask_eq_one_of_collar m x hx.1 hx.2.1 hx.2.2
    rcases charged_endpoint_vectorAntiWick_or_componentTail window hwindow mask hmask hmaskBound hmaskPos
      core hcorePhase hplateau (Uref r) φ (by positivity : 0 ≤ δ / (2 * cap)) hφ.le hhit with
      ⟨ψpacket, hψpacket, hψnorm, hlocal⟩ | ⟨i, htail⟩
    · subst ψpacket
      exact Or.inl ⟨φ, hφ, hφband, hψnorm, hlocal⟩
    · rcases charged_expandingCollarTail_has_component (shortTimeFourierIsometry window hwindow) m
        (vectorL2Coordinates vol (Uref r) i) htail with hspatial | hlow | hhigh
      · exact Or.inr (Or.inl ⟨i, hspatial⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hlow⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hhigh⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))

end NavierStokes
