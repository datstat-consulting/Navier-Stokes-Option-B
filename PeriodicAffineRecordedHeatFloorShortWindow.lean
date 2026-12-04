import PeriodicAffineRecordedForcedShortWindowParent
import PeriodicAffineHeatFloorLeakageAbsorption
import ForcedAdjointFixedHorizonCap
import PeriodicAffineCutoffMovingCoreCell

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
/-- At large scales the recorded forced cutoff test yields an endpoint
    packet, charged shell work, or a registered strict parent. Metric
    leakage is absorbed uniformly on these heat-floor chart windows. -/
theorem SolvesOn.exists_periodicAffine_recordedForced_shortWindow_parent_or_shell_above_scale
    {K : Set V} (hK : IsCompact K) {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ x, |χ x| ≤ 1)
    {R K₀ cutCap H Eframe δ generatorBound detectorBound : ℝ}
    (hR : 0 ≤ R) (hK₀ : 0 ≤ K₀) (hcutCap : 0 ≤ cutCap) (hH : 0 ≤ H)
    (hEframe : 0 ≤ Eframe) (hδ : 0 < δ)
    (hχ' : ∀ i : Fin 3, ∀ x, |fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K₀)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (hgeneratorBound : 0 ≤ generatorBound) (hdetectorBound : 0 ≤ detectorBound)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    ∃ Λ ≥ (1 : ℝ),
    ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
    ∀ (M origin a b : ℝ), 1 ≤ M → M ≤ cutCap * (scale : ℝ) ^ (5 / 9 : ℝ) →
      a < b → b - a ≤ H →
    ∀
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b))
    (Uref : ℝ → Packet)
    (hUref : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, Uref t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (g : ℝ → Packet) (hg : ContinuousOn g (Icc a b))
    (hgband : ∀ t ∈ Icc a b, g t ∈ annularEuclideanSolenoidalBand K)
    (hAinv : ∀ t ∈ Icc a b, ∀ v ∈ annularEuclideanSolenoidalBand K,
      (A t).adjoint v ∈ annularEuclideanSolenoidalBand K)
    (hAnorm : ∀ t ∈ Icc a b, ‖A t‖ ≤ generatorBound)
    (hgnorm : ∀ t ∈ Icc a b, ‖g t‖ ≤ detectorBound)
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
  obtain ⟨Z, hZ, hcapUniform⟩ :=
    exists_forcedAdjoint_fixedHorizon_cap hgeneratorBound hdetectorBound hH
  obtain ⟨Λ₀, hΛ₀, habsorb⟩ :=
    hu.exists_periodicAffine_heatFloor_leakage_small (ι := Unit) hν hEframe hcutCap hR hK₀
      hZ.le hH (by positivity : 0 < δ / 4) χ hχ hc hχ₁ hχ' hsupp hK C hC
  let Λ := max Λ₀ (2 * (Eframe * ‖chart.toContinuousLinearMap‖ * R) + 1)
  have hΛ : 1 ≤ Λ := hΛ₀.trans (le_max_left _ _)
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale M origin a b hM hcut hab hwindow F center hclock hchart A hA Uref hUref
    g hg hgband hAinv hAnorm hgnorm D E hD hE hbound hdiv Dop hDop hformula
    R₀ sourceC reset bound current horizon level hR₀ hball hsourceC hsourceBound
    hFc hFic hframes hdet hcenter hmean hreset hcurrent hhorizon hboundpos
    hsourceBudget hshort J events active hevents hregistry hresolution cap
  let corner (t : ℝ) : Space := fun i => center t i - 1 / 2
  have hlarge : 2 * (Eframe * ‖chart.toContinuousLinearMap‖ * R) < (scale : ℝ) :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans hscale)
  have hcore : ∀ t ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
      affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)} :=
    cutoff_support_fits_moving_centered_cells (zero_lt_one.trans_le (hΛ.trans hscale))
      hEframe hR hlarge F center (fun t ht => (hframes t ht).1) χ hsupp
  obtain ⟨hcap, z, hterm, hz, hzW, hzcap, hrest⟩ :=
    hu.exists_periodicAffine_recordedForced_shortWindow_parent_or_residual hK hν hM hab scale F center
      hclock hchart χ hχ hc A hA Uref hUref g hg hgband hδ hgeneratorBound hdetectorBound hAinv hAnorm hgnorm
      C hC hD hE hbound hdiv Dop hDop hformula hR₀ hball hEframe hsourceC hsourceBound (hΛ.trans hscale)
      hFc hFic hframes hdet hcenter corner hcore hmean hreset hcurrent hhorizon hboundpos
      hsourceBudget hshort J events active hevents hregistry hresolution
  refine ⟨hcap, z, hterm, hz, hzW, hzcap, ?_⟩
  intro L w G clock B χS W Vcut cutoffW q Fprime rem tail
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  obtain ⟨U, Ψ, Ψ', f, s, hΨ, hΨ', hU, hrep, hrep', hs, hs₂, hcont, hleak, hsource, halt⟩ := hrest
  refine ⟨U, Ψ, Ψ', f, s, hΨ, hΨ', hU, hrep, hrep', hs, hs₂, hcont, hleak, hsource, ?_⟩
  intro shell r hr hresetWindow hcharge
  rcases halt r hr hresetWindow hcharge with hendpoint | hchargedLeak | hfinal
  · exact Or.inl hendpoint
  · exfalso
    have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1
    have hlength : b - r ≤ H := (sub_le_sub_left hr.1 b).trans hwindow
    have hcapZ : cap ≤ Z := hcapUniform (b - a) ⟨sub_nonneg.mpr hab.le, hwindow⟩
    have hcell (t : ℝ) (ht : t ∈ Icc r b) :
        tsupport (fun x : Space => χ (chart.symm x)) ⊆
          affinePosition (scale : ℝ) (center t) (F t) ⁻¹' periodicCell (corner t) := by
      intro y hy
      have h := hcore t (hsub ht) hy
      exact ⟨fun i => (h i).1.le, fun i => (h i).2⟩
    have hU' (t : ℝ) (ht : t ∈ Icc r b) : ∀ᵐ y ∂vol,
        U t y = complexAffineVelocity (χ y • affineOneForm clock center B u (chart y, t)) := by
      simpa only [Vcut, χS, W, chart.symm_apply_apply] using hU t (hsub ht)
    have hw (t : ℝ) (ht : t ∈ Icc r b) : w t ∈ packetFourierBand K ∧ ‖w t‖ ≤ Z := by
      have hfixed := (mem_annularEuclideanSolenoidalBand.mp (hzW t (hsub ht))).2
      change L (z t) ∈ packetFourierBand K ∧ ‖L (z t)‖ ≤ Z
      rw [hfixed]
      exact ⟨(mem_annularEuclideanSolenoidalBand.mp (hzW t (hsub ht))).1,
        (hzcap t (hsub ht)).trans hcapZ⟩
    have hsmall := habsorb scale ((le_max_left _ _).trans hscale) M hM hcut origin r b hr.2.le hlength F center corner
      (hclock.mono_left hsub) (fun t ht => hframes t (hsub ht)) (fun t ht => hdet t (hsub ht)) hcell
      U s (fun (_ : Unit) t => w t) hU' (fun t ht => (hs t (hsub ht)).2)
      (fun _ t ht => hw t ht) (fun _ => hleak.mono hsub) ()
    exact (not_lt_of_ge hchargedLeak) hsmall
  · exact Or.inr hfinal

end NavierStokes
