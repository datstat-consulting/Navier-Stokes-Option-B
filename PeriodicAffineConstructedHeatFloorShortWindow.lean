import PeriodicAffineRecordedHeatFloorShortWindow
import PeriodicAffineHeatFloorGenerator
import PeriodicAffineHeatFloorMetricCoefficients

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
/-- The adjoint generator and its norm bound are chosen from the heat-floor
    chart class before selecting a particular window. The exact recorded
    transposition then gives an endpoint packet, shell work, or a strict parent. -/
theorem SolvesOn.exists_periodicAffine_constructedForced_shortWindow_parent_or_shell_above_scale
    {K : Set V} (hK : IsCompact K) {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    {rin rout : ℝ} (hrin : 0 < rin) (hrout : 0 ≤ rout)
    (hinner : ∀ ξ ∈ K, rin ≤ ‖ξ‖) (houter : ∀ ξ ∈ K, ‖ξ‖ ≤ rout)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ x, |χ x| ≤ 1)
    {R K₀ cutCap H Eframe δ detectorBound : ℝ}
    (hR : 0 ≤ R) (hK₀ : 0 ≤ K₀) (hcutCap : 0 ≤ cutCap) (hH : 0 ≤ H)
    (hEframe : 0 ≤ Eframe) (hδ : 0 < δ)
    (hχ' : ∀ i : Fin 3, ∀ x, |fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K₀)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (hdetectorBound : 0 ≤ detectorBound)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    ∃ generatorBound ≥ (0 : ℝ), ∃ Λ ≥ (1 : ℝ),
    ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
    ∀ (M origin a b : ℝ), 1 ≤ M → M ≤ cutCap * (scale : ℝ) ^ (5 / 9 : ℝ) →
      a < b → b - a ≤ H →
    ∀
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (Uref : ℝ → Packet)
    (hUref : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, Uref t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (g : ℝ → Packet) (hg : ContinuousOn g (Icc a b))
    (hgband : ∀ t ∈ Icc a b, g t ∈ annularEuclideanSolenoidalBand K)
    (hgnorm : ∀ t ∈ Icc a b, ‖g t‖ ≤ detectorBound)
    {R₀ sourceC reset bound current horizon level : ℝ}
    (hR₀ : 0 ≤ R₀) (hball : K ⊆ Metric.closedBall (0 : V) R₀)
    (hsourceC : 0 ≤ sourceC) (hsourceBound : CutoffAdjointHighSourceBound K Eframe χ sourceC)
    (hFc : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b))
    (hFic : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b))
    (hframes : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ Eframe ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ Eframe)
    (hdet : ∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    (hcenter : ContinuousOn center (Icc a b))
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
      (d := (((δ / 4) / 2) / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current),
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let Pband := (packetFourierBand K).starProjection
    let Lband := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    ∃ A Dop : ℝ → Packet →L[ℝ] Packet,
    (∀ t ∈ Icc a b, ‖A t‖ ≤ generatorBound) ∧ ContinuousOn A (Icc a b) ∧
    (∀ t ∈ Icc a b, ∀ v ∈ annularEuclideanSolenoidalBand K,
      (A t).adjoint v ∈ annularEuclideanSolenoidalBand K) ∧
    (∀ t ∈ Icc a b, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (Dop t v) : Packet) ξ =
        ((ν * (-affineMetricDiffusionSymbol (euclideanPressureFrame (F t)) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ) ∧
    (∀ t v, (A t).adjoint v = Dop t v + Pband (Lband
      ((affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
        ((affineCompactBandDrift hK C (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
            (fun x => u (x, physicalTime scale origin t)))).adjoint (Lband (Pband v)) -
          (affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
            (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
              (center t)).comp (F t).toContinuousLinearMap)).adjoint (Lband (Pband v)))))) ∧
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
  obtain ⟨generatorBound, hgeneratorBound, Λgen, hΛgen, hgenerate⟩ :=
    hu.exists_periodicAffine_heatFloor_generator hν hEframe hcutCap hR hK₀ hrin hrout hK hinner houter
      χ hχ hc hχ₁ hχ' hsupp C hC
  obtain ⟨Λrecorded, hΛrecorded, hrecorded⟩ :=
    hu.exists_periodicAffine_recordedForced_shortWindow_parent_or_shell_above_scale
      hK hν.le χ hχ hc hχ₁ hR hK₀ hcutCap hH hEframe hδ hχ' hsupp hgeneratorBound hdetectorBound C hC
  obtain ⟨_, _, _, _, _, _, M₀, hM₀, B₀, hB₀, hcoeff⟩ :=
    hu.exists_periodicAffine_heatFloor_metric_coefficients hν.le hEframe hcutCap hR hK₀
      χ hχ hc hχ₁ hχ' hsupp hK C
  let Λ := max Λgen Λrecorded
  refine ⟨generatorBound, hgeneratorBound, Λ, hΛgen.trans (le_max_left _ _), ?_⟩
  intro scale hscale M origin a b hM hcut hab hwindow F center hclock hchart Uref hUref
    g hg hgband hgnorm R₀ sourceC reset bound current horizon level hR₀ hball hsourceC hsourceBound
    hFc hFic hframes hdet hcenter hmean hreset hcurrent hhorizon hboundpos
    hsourceBudget hshort J events active hevents hregistry hresolution
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro Pband Lband
  have hscaleGen : Λgen ≤ (scale : ℝ) := (le_max_left _ _).trans hscale
  have hscaleRecorded : Λrecorded ≤ (scale : ℝ) := (le_max_right _ _).trans hscale
  have hscale₁ : 1 ≤ (scale : ℝ) := hΛgen.trans hscaleGen
  obtain ⟨A, Dop, hAnorm, hA, hAinv, hDop, hformula⟩ :=
    hgenerate scale hscaleGen M hM hcut a b hab.le origin center F hclock hchart hframes
  have hpower : (scale : ℝ) ^ (-(19 / 18 : ℝ)) ≤ 1 := by
    rw [← Real.rpow_zero (scale : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hscale₁ (by norm_num)
  have hbounded (t : ℝ) (ht : t ∈ Icc a b) :=
    hcoeff (physicalTime scale origin t) (hclock ht) scale hscale₁ M hM hcut (F t)
      (hframes t ht).1 (hframes t ht).2 (center t)
  have hbound (t : ℝ) (ht : t ∈ Icc a b) (i : Fin 3) (y : V) :
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ M₀ :=
    (hbounded t ht).2.2.2.1 i y |>.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpower hM₀)
  have hdiv (t : ℝ) (ht : t ∈ Icc a b) (y : V) :
      |schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t))) y| ≤ B₀ :=
    (hbounded t ht).2.2.2.2 y |>.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpower hB₀)
  refine ⟨A, Dop, hAnorm, hA, hAinv, hDop, hformula, ?_⟩
  exact hrecorded scale hscaleRecorded M origin a b hM hcut hab hwindow F center hclock hchart
    A hA Uref hUref g hg hgband hAinv hAnorm hgnorm hM₀ hB₀ hbound hdiv Dop hDop
    (fun t _ v => hformula t v) hR₀ hball hsourceC hsourceBound hFc hFic hframes hdet hcenter hmean
    hreset hcurrent hhorizon hboundpos hsourceBudget hshort J events active hevents hregistry hresolution

end NavierStokes
