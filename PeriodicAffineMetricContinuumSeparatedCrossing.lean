import PeriodicAffineMetricContinuumAdmissible
import PeriodicAffineMetricRegisteredSeparatedCrossing
import AffineDualMetricUniformDecay
import AffineDualMetricDecayNorm

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology Classical

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096

private theorem projected_adjoint_difference
    (P L G : Packet →L[ℝ] Packet) (x y : Packet) :
    P (L (G (x - y))) = P (L (-G y + G x)) := by
  calc
    _ = P (L (G x - G y)) := by rw [map_sub]
    _ = P (L (-G y + G x)) := by rw [sub_eq_add_neg, add_comm]

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 15000000 in
/-- A Galerkin-limit crossing yields a registered parent or separately
    detects shell work and metric/off-band leakage. -/
theorem SolvesOn.exists_periodicLowFrequency_metricDrift_adjoint_parent_or_separatedResidual_crossing
    {K : Set V} (hK : IsCompact K) {T ν origin M a b radius E κ H Rcut Kcut : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a < b)
    (hκ : 0 < κ) (scale : ℝˣ) (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hH : 0 ≤ H) (hRcut : 0 ≤ Rcut) (hKcut : 0 ≤ Kcut)
    (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ Kcut)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rcut)
    (hessian : ∀ t ∈ Icc a b, ∀ y ∈ Metric.closedBall (0 : V) Rcut,
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale (F t)
        (periodicLowFrequencyVelocity M (fun z => u (z, physicalTime scale origin t)))
        (center t))) y‖ ≤ H)
    (hradius : 0 ≤ radius) (hE : 0 < E)
    (hframe : ∀ t ∈ Icc a b, ‖(euclideanPressureFrame (F t)).toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, radius ≤ ‖ξ‖)
    (hgapBudget : (κ + 3 * ((H * Rcut ^ 2) * Kcut) / 2) * E ^ 2 ≤
      ν * ((2 * Real.pi) ^ 2 * radius ^ 2))
    (padding : ℝ) (φ : Packet) (hφ : φ ∈ annularEuclideanSolenoidalBand K)
    {frontier : ℝ} (hfrontier : 0 < frontier)
    (hhit : ∀ v : Packet, (∀ᵐ y ∂vol, v y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, b))) → frontier ≤ |⟪v, φ⟫_ℝ|)
    {R₀ Eframe sourceC rootScale reset bound horizon current level : ℝ}
    (hR₀ : 0 ≤ R₀) (hKball : K ⊆ Metric.closedBall (0 : V) R₀)
    (hEframe : 0 ≤ Eframe) (hsourceC : 0 ≤ sourceC)
    (hsourceBound : CutoffAdjointHighSourceBound K Eframe χ sourceC)
    (hscale : 1 ≤ (scale : ℝ)) (hφnorm : ‖φ‖ ≤ 1)
    (hframes : ∀ τ ∈ Icc a b, ‖(F τ).toContinuousLinearMap‖ ≤ Eframe ∧
      ‖(F τ).symm.toContinuousLinearMap‖ ≤ Eframe)
    (hdet : ∀ τ ∈ Icc a b, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1)
    (corner : ℝ → Space)
    (hcore : ∀ τ ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
      affinePosition (scale : ℝ) (center τ) (F τ) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)})
    (hmean₀ : velocityFourierCoeff u₀ 0 = 0)
    (hfloor : 0 < RecurrentBlockBandExit.heatInputFloor rootScale)
    (hlower : 4 * RecurrentBlockBandExit.heatInputFloor rootScale ≤ M)
    (hreset : 0 ≤ reset) (hstart : reset ≤ physicalTime scale origin a)
    (hcurrent : physicalTime scale origin b ≤ current) (hhorizon : physicalTime scale origin b ≤ horizon)
    (hboundpos : 0 < bound)
    (hbudget : sourceC * ((1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * Eframe) ^ 2) ^ 2 / (2 * κ)) ≤ bound ^ 2)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (hregistry : HighFirstInputPhysicalL2SourceCoverage hu horizon (frontier / 4) bound J)
    (hresolution : RegisteredHighWindowResolution (reset := reset) (scale := rootScale)
      (d := ((frontier / 4) / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current) :
    let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun z => u (z, physicalTime scale origin t))
    let Fprime (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        (center t)).comp (F t).toContinuousLinearMap
    let A (t : ℝ) := euclideanPressureFrame (F t)
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    ∃ (C : Packet →L[ℝ] Packet) (z : ℝ → Packet), z b = φ ∧
      (∀ t ∈ Icc a b, z t ∈ packetFourierBand K) ∧
      (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
        Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) ∧
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let clock := physicalTime scale origin
    let Bframe := parabolicFrame (fun _ => scale) F
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm clock center Bframe u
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
    let C₀ := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * Eframe) ^ 2
    0 < C₀ ∧ (∀ t ∈ Icc a b, ‖z t‖ ≤ C₀ * Real.exp (-κ * (b - t))) ∧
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
  intro ρ Fprime A
  obtain ⟨B, D, C, z, hC, hsymbol, hformula, hB, hzterm, hevol, hzband, hdecay⟩ :=
    hu.exists_periodicLowFrequency_metricDrift_admissible_adjoint hK hν.le hM hab hκ scale center F
      hclock hchart χ hχ hc hH hRcut hKcut hχ₁ hχ' hsupp hessian
      hradius hE hframe hbandRadius hgapBudget padding φ hφ
  have hbounds (t : ℝ) (ht : t ∈ Icc a b) :=
    hu.periodicLowCutoffTaylorCoefficients_bounds_of_hessian (hclock ht) scale (F t) (center t)
      χ hχ hc hH hRcut hKcut hχ₁ hχ' hsupp (hessian t ht)
  have hbound (t : ℝ) (ht : t ∈ Icc a b) := (hbounds t ht).1
  have hdiv (t : ℝ) (ht : t ∈ Icc a b) := (hbounds t ht).2
  obtain ⟨_hFderiv, hFcont, hFinv, _hFprime, _hAinv⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν.le hM hab.le scale center F hclock hchart
  have hcenter : ContinuousOn center (Icc a b) := fun τ hτ => (hchart τ hτ).1.continuousWithinAt
  let C₀ := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * Eframe) ^ 2
  have ⟨hC₀, hnormDecay⟩ := affineDualMetric_decay_norm_uniform hEframe F z φ hφnorm ⟨hab.le, le_rfl⟩ hframes hdecay
  have hhit' (v : Packet) (hv : ∀ᵐ y ∂vol, v y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, b))) :
      frontier ≤ |⟪v, affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z b)⟫_ℝ| := by
    rw [hzterm, (mem_annularEuclideanSolenoidalBand.mp hφ).2]
    exact hhit v hv
  refine ⟨C, z, hzterm, hzband, hdecay, hC₀, hnormDecay, ?_⟩
  exact hu.exists_periodicAffine_metricDrift_parent_or_separatedResidual_crossing hK hν hM hab scale F center hclock hchart
    χ hχ hc B hB z hevol hzband C hC (mul_nonneg hH (sq_nonneg _))
      (by positivity : 0 ≤ 3 * ((H * Rcut ^ 2) * Kcut)) hbound hdiv D hsymbol hformula
      hκ hfrontier hC₀ hnormDecay hhit' hR₀ hKball hEframe hsourceC hsourceBound hscale
      hFcont hFinv hframes hdet hcenter corner hcore hmean₀ hfloor hlower hreset hstart hcurrent hhorizon
      hboundpos hbudget J events active hregistry hresolution

end NavierStokes
