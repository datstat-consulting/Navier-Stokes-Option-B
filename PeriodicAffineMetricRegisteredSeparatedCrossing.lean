import PeriodicAffineMetricSeparatedWorkCrossing
import PeriodicAffineCutoffProjectedParent
import MetricWeakSourceCrossing
import PeriodicAffineCutoffL2Bound
import PeriodicAffineMetricSourceLeakageContinuity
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
/-- A physical cutoff crossing produces a registered parent or detects
    cutoff-shell or metric/off-band leakage work on its last window. -/
theorem SolvesOn.exists_periodicAffine_metricDrift_parent_or_separatedResidual_crossing
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b)) (z : ℝ → Packet)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K)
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
      ∀ t ∈ Icc a b, (A t).adjoint (z t) = Dop t (z t) + P (L
        (-(affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
            ((affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
              (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
                (center t)).comp (F t).toContinuousLinearMap)).adjoint (L (P (z t)))) +
          (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
            ((affineCompactBandDrift hK C (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
              (fun x => u (x, physicalTime scale origin t)))).adjoint (L (P (z t)))))))
    {κ frontier C₀ : ℝ} (hκ : 0 < κ) (hfrontier : 0 < frontier) (hC₀ : 0 < C₀)
    (hdecay : ∀ t ∈ Icc a b, ‖z t‖ ≤ C₀ * Real.exp (-κ * (b - t)))
    (hhit : ∀ v : Packet,
      (∀ᵐ y ∂vol, v y = complexAffineVelocity
        (χ y • affineOneForm (physicalTime scale origin) center
          (parabolicFrame (fun _ => scale) F) u (chart y, b))) →
      frontier ≤ |⟪v, affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z b)⟫_ℝ|)
    {R₀ Eframe sourceC rootScale reset bound horizon current level : ℝ}
    (hR₀ : 0 ≤ R₀) (hKball : K ⊆ Metric.closedBall (0 : V) R₀)
    (hEframe : 0 ≤ Eframe) (hsourceC : 0 ≤ sourceC)
    (hsourceBound : CutoffAdjointHighSourceBound K Eframe χ sourceC)
    (hscale : 1 ≤ (scale : ℝ))
    (hFcont : ContinuousOn (fun τ => (F τ).toContinuousLinearMap) (Icc a b))
    (hFicont : ContinuousOn (fun τ => (F τ).symm.toContinuousLinearMap) (Icc a b))
    (hframe : ∀ τ ∈ Icc a b, ‖(F τ).toContinuousLinearMap‖ ≤ Eframe ∧
      ‖(F τ).symm.toContinuousLinearMap‖ ≤ Eframe)
    (hdet : ∀ τ ∈ Icc a b, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1)
    (hcenter : ContinuousOn center (Icc a b)) (corner : ℝ → Space)
    (hcore : ∀ τ ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
      affinePosition (scale : ℝ) (center τ) (F τ) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)})
    (hmean₀ : velocityFourierCoeff u₀ 0 = 0)
    (hfloor : 0 < RecurrentBlockBandExit.heatInputFloor rootScale)
    (hlower : 4 * RecurrentBlockBandExit.heatInputFloor rootScale ≤ M)
    (hreset : 0 ≤ reset) (hstart : reset ≤ physicalTime scale origin a)
    (hcurrent : physicalTime scale origin b ≤ current) (hhorizon : physicalTime scale origin b ≤ horizon)
    (hboundpos : 0 < bound) (hbudget : sourceC * (C₀ ^ 2 / (2 * κ)) ≤ bound ^ 2)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (hregistry : HighFirstInputPhysicalL2SourceCoverage hu horizon (frontier / 4) bound J)
    (hresolution : RegisteredHighWindowResolution (reset := reset) (scale := rootScale)
      (d := ((frontier / 4) / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current) :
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
    let N := periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∃ (U : ℝ → Packet) (Ψ Ψ' : V × ℝ → C³) (f : ℝ → 𝓢(V, C³)) (s : ℝ → Packet),
      ContinuousOn Ψ (univ ×ˢ Icc a b) ∧ ContinuousOn Ψ' (univ ×ˢ Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (chart y, t))) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, U t = (f t).toLp 2 vol ∧ RepresentsFourierSobolev 1 (U t) (s t)) ∧
      ContinuousOn (fun t => ⟪U t, w t⟫_ℝ) (Icc a b) ∧
      let high (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, t))
      let shell (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))
      let leak (t : ℝ) :=
        ⟪affineFramePacketStretch (F t) (Fprime t) (U t - G t (U t)), w t⟫_ℝ +
        ⟪affineFramePacketStretch (F t) (Fprime t) (G t (U t - P (U t))), w t⟫_ℝ -
        ⟪U t - G t (U t), (affineCompactBandDrift hK C (q t)).adjoint (w t)⟫_ℝ -
        ⟪G t (U t - P (U t)), (affineCompactBandDrift hK C (q t)).adjoint (w t)⟫_ℝ -
        ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t) (s t - C (P (U t)))), w t⟫_ℝ
      ContinuousOn high (Icc a b) ∧ ContinuousOn shell (Icc a b) ∧ ContinuousOn leak (Icc a b) ∧
      ∃ cap > (0 : ℝ), frontier / 2 ≤ |⟪U a, w a⟫_ℝ| ∨
        ∃ r ∈ Ioo a b, |⟪U r, w r⟫_ℝ| = frontier / 2 ∧
          (∀ t ∈ Ioc r b, frontier / 2 < |⟪U t, w t⟫_ℝ|) ∧
          b - r ≤ Real.log (2 * (cap * C₀) / frontier) / κ ∧
          ((∃ packets : Finset OwnershipInteractionPacketIndex,
              (∀ j ∈ packets, j.2 ∈ J ∧
                ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.1) ∧
              ((frontier / 4) / (4 * bound)) ^ 2 ≤
                affineBundleChargeSq hu (physicalTime scale origin r) (physicalTime scale origin b) packets ∧
              ∃ second : Bool, ∃ Q ⊆ packets,
                ((frontier / 4) / (4 * bound)) ^ 2 / 4 ≤
                  affineBundleChargeSq hu (physicalTime scale origin r) (physicalTime scale origin b) Q ∧
                ∃ x ∈ events, x ∈ active ∧ x.1 = Q.image (fun j => if second then j.2.2 else j.2.1) ∧
                  AffineStrictParentAtLevel hu reset (physicalTime scale origin b) level x) ∨
            frontier / 8 ≤ |∫ t in r..b, shell t| ∨
            frontier / 8 ≤ |∫ t in r..b, leak t|) := by
  classical
  intro L w G clock B χS W Vcut cutoffW q Fprime rem tail N
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  obtain ⟨U, Ψ, Ψ', f, scoord, hΨ, hΨ', hU, hrep, hrep1, hcont,
    hhighCont, hshellCont, hleakCont, cap, hcap, hcross⟩ :=
    hu.exists_periodicAffine_metricDrift_separatedWork_crossing hK hν.le hM hab scale F center hclock hchart
      χ hχ hc A hA z hz hband C hC hD hE hbound hdiv Dop hDop hformula hκ hfrontier hC₀ hdecay hhit
  refine ⟨U, Ψ, Ψ', f, scoord, hΨ, hΨ', hU, hrep, hrep1, hcont,
    hhighCont, hshellCont, hleakCont, cap, hcap, ?_⟩
  rcases hcross with hresetTest | ⟨r, hr, hhalf, hafter, hwindow, hbranch⟩
  · exact Or.inl hresetTest
  · refine Or.inr ⟨r, hr, hhalf, hafter, hwindow, ?_⟩
    rcases hbranch with hhigh | hresidual
    · left
      have hstart' : reset ≤ physicalTime scale origin r :=
        hstart.trans (physicalTime_monotone scale origin hr.1.le)
      have hmeantime (τ : ℝ) (hτ : τ ∈ Icc a b) :
          velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ)) 0 = 0 :=
        (hu.velocityFourierCoeff_zero_eq_initial hν (hclock hτ)).trans hmean₀
      have hzc : ContinuousOn z (Icc a b) := fun τ hτ => (hz τ hτ).continuousWithinAt
      have hcharge : 0 < frontier / 4 := by positivity
      have hwork : frontier / 4 ≤ |∫ τ in Ioc r b, ∫ y : V,
          dotVelocity (complexPacketRealVelocity (Ψ (y, τ)))
            (periodicAffineLowCutoffHighConvection M scale origin F center χS u (chart y, τ))| := by
        rw [← intervalIntegral.integral_of_le hr.2.le]
        exact hhigh
      exact hu.cutoffAdjoint_projected_highWork_parent_of_decay hK hR₀ hKball hEframe χ hχ hc
        sourceC hsourceC hsourceBound scale hscale ⟨hr.1.le, hr.2.le⟩ ⟨hab.le, le_rfl⟩ hr.2
        hfloor hlower F hFcont hFicont hframe hdet center hcenter corner hcore
        hclock hmeantime z hband Ψ hΨ hrep hκ hC₀.le hzc hdecay hreset hstart' hcurrent hhorizon
        hcharge hwork bound hboundpos hbudget J events active hregistry hresolution
    · exact Or.inr hresidual

end NavierStokes
