import PeriodicRecordedAffineAdjointReset
import PeriodicAffineMetricContinuumAdmissible
import PeriodicAffineMetricCompactWorkBalance
import PeriodicAffineCutoffL2Continuity
import AffineMetricLeakageFamilyTrace

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 1500000 in
set_option maxHeartbeats 15000000 in
/-- The registered terminal detector and the Galerkin-limit affine
    adjoint give the exact three-work balance on the last lower window,
    with its two endpoint readings and adjoint square budget. -/
theorem SolvesOn.exists_recordedVelocity_affineAdjoint_threeWorkCrossing
    {K : Set V} (hK : IsCompact K) {T ν reset E Emetric κ lower upper cap radius H Rcut Kcut : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : reset ∈ Ico 0 T)
    (hE : 0 ≤ E) (hEmetric : 0 < Emetric) (hκ : 0 < κ)
    (hlower : 0 < lower) (hupper : lower < upper) (hcap : 0 ≤ cap)
    (hradius : 0 ≤ radius) (hbandRadius : ∀ ξ ∈ K, radius ≤ ‖ξ‖)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hH : 0 ≤ H) (hRcut : 0 ≤ Rcut) (hKcut : 0 ≤ Kcut)
    (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ Kcut)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rcut)
    (hgapBudget : (κ + 3 * ((H * Rcut ^ 2) * Kcut) / 2) * Emetric ^ 2 ≤
      ν * ((2 * Real.pi) ^ 2 * radius ^ 2)) :
    ∃ Λ ≥ (1 : ℝ), ∃ S > (0 : ℝ),
    ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
    ∀ {origin a b cutoff frontier : ℝ} {P : Finset OwnershipInputPacketIndex}, a < b →
      physicalTime scale origin a = reset →
      HeatInputVelocityParent u reset (physicalTime scale origin b) cutoff frontier P →
      let D := ownershipInputClusterModes P
      ∃ v : WaveVector → ComplexVelocity, (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
        (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
        (∀ t ∈ Ico reset (physicalTime scale origin b),
          ‖periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))‖ <
          (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, physicalTime scale origin b)))).re) ∧
      ∀ {M : ℝ}, 1 ≤ M →
      ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space),
      MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T) →
      SolvesAffineChartOn
        (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b) →
      (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
        ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
      (∀ t ∈ Icc a b, ‖(euclideanPressureFrame (F t)).toContinuousLinearMap‖ ≤ Emetric) →
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.closedBall (0 : V) Rcut,
        ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale (F t)
          (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
          (center t))) y‖ ≤ H) →
      let clock := physicalTime scale origin
      let field (t : ℝ) (y : V) := complexAffineVelocity
        (χ y • affineOneForm clock center (parabolicFrame (fun _ => scale) F) u (chart y, t))
      letI : CompleteSpace (packetFourierBand K) :=
        (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      let proj := (packetFourierBand K).starProjection
      (∀ t ∈ Icc a b, ∀ U : Packet, (∀ᵐ y ∂volume, U y = field t y) → ‖proj U‖ ≤ cap) →
      ∀ (padding : ℝ) (φ : Packet), φ ∈ annularEuclideanSolenoidalBand K → ‖φ‖ ≤ 1 →
      ∀ error : ℝ,
      (∀ U : Packet, (∀ᵐ y ∂volume, U y = field b y) →
        |⟪U, φ⟫_ℝ - Real.sqrt (scale : ℝ) *
          (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, clock b)))).re| ≤ error) →
      upper + error ≤ Real.sqrt (scale : ℝ) * (Real.sqrt frontier / (4 * cutoff)) →
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
      let stretch (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
        (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)).comp
          (F t).toContinuousLinearMap)
      let drift (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, clock t))
      let B := (1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2) ^ 2 / (2 * κ)
      ∃ (C : Packet →L[ℝ] Packet) (z U s : ℝ → Packet) (Ψ : V × ℝ → C³)
        (value high shell leak : ℝ → ℝ),
        (∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) ∧ z b = φ ∧
        ContinuousOn z (Icc a b) ∧ (∀ t ∈ Icc a b, z t ∈ packetFourierBand K) ∧
        (∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t)) ∧
        (∀ t ∈ Icc a b, ∀ᵐ y ∂volume, U t y = field t y) ∧
        (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[volume] (L (z t) : V → C³)) ∧
        (∀ t, value t = ⟪U t, L (z t)⟫_ℝ) ∧
        (∀ t, high t = ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
          (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, t))) ∧
        (∀ t, shell t = ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
          (periodicAffineLowCutoffShellSource ν M scale origin F center (fun x => χ (chart.symm x)) u p (chart y, t))) ∧
        (leak = affineMetricLeakageFamilyTrace proj C G stretch
          (fun t => affineCompactBandDrift hK C (drift t)) U s (fun (_ : Unit) t => L (z t)) drift ()) ∧
        (∀ r ∈ Ioo a b, value b - value r =
          (∫ t in r..b, high t) + (∫ t in r..b, shell t) + ∫ t in r..b, leak t) ∧
        upper ≤ |value b| ∧
        ∃ q ∈ Ioo a b, |value q| = lower ∧ (∀ t ∈ Ioc q b, lower < |value t|) ∧ b - q < S ∧
          (∫ t in q..b, ‖L (z t)‖ ^ 2) ≤ B := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  obtain ⟨Λ, hΛ, S, hS, hRecorded⟩ :=
    hu.exists_recordedVelocity_affineAdjoint_lastLower_of_projectedCap (packetFourierBand K)
      hr hE hκ hlower hupper hcap χ hχ.continuous hc
  refine ⟨Λ, hΛ, S, hS, ?_⟩
  intro scale hscale origin a b cutoff frontier P hab hreset hparent D
  obtain ⟨v, hv, hsol, hunit, hfirst, hRecorded⟩ := hRecorded scale hscale hab.le hreset hparent
  refine ⟨v, hv, hsol, hunit, hfirst, ?_⟩
  intro M hM center F hclock hchart hframes hmetricF hessian clock field
    proj hsize padding φ hφ hφnorm error hcompare hthreshold L G stretch drift B
  obtain ⟨A, Dop, C, z, hC, hsymbol, hformula, hA, hzterm, hevol, hzband, hdecay⟩ :=
    hu.exists_periodicLowFrequency_metricDrift_admissible_adjoint hK hν hM hab hκ scale center F
      hclock hchart χ hχ hc hH hRcut hKcut hχ₁ hχ' hsupp hessian
      hradius hEmetric hmetricF hbandRadius hgapBudget padding φ hφ
  have hbounds (t : ℝ) (ht : t ∈ Icc a b) :=
    hu.periodicLowCutoffTaylorCoefficients_bounds_of_hessian (hclock ht) scale (F t) (center t)
      χ hχ hc hH hRcut hKcut hχ₁ hχ' hsupp (hessian t ht)
  have hdivNonneg : 0 ≤ 3 * ((H * Rcut ^ 2) * Kcut) := by positivity
  obtain ⟨U, Ψ, s, hΨ, hU, hrep, hs, _, _, _, _, hBalance⟩ :=
    hu.exists_periodicAffine_metricDrift_compactThreeWorkBalance hK hν hM hab scale F center hclock hchart
      χ hχ hc A hA z hevol hzband C hC (mul_nonneg hH (sq_nonneg _)) hdivNonneg
      (fun t ht => (hbounds t ht).1) (fun t ht => (hbounds t ht).2) Dop hsymbol hformula
  have hU' (t : ℝ) (ht : t ∈ Icc a b) : ∀ᵐ y ∂volume, U t y = field t y := by
    filter_upwards [hU t ht] with y hy
    simpa only [field, clock, chart.symm_apply_apply] using hy
  have hUC := hu.continuousOn_periodicAffine_cutoff_L2 scale F center hclock hchart χ hχ.continuous hc U hU
  have hzC : ContinuousOn z (Icc a b) := fun t ht => (hevol t ht).continuousWithinAt
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  let w (t : ℝ) := L (z t)
  have hw : ∀ t ∈ Icc a b, w t ∈ packetFourierBand K :=
    fun t ht => affinePhysicalLeray_mem_packetFourierBand _ K (hzband t ht)
  obtain ⟨_, hValueB, _, hEnergy, q, hq, hLower, hAfter, hWindow⟩ :=
    hRecorded center F U z φ error hframes (hU' a ha) hUC hzC hw (fun t ht => hsize t ht (U t) (hU' t ht))
      hφnorm (mem_annularEuclideanSolenoidalBand.mp hφ).2 hzterm hdecay (hcompare (U b) (hU' b hb)) hthreshold
  let value (t : ℝ) := ⟪U t, w t⟫_ℝ
  let high (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, t))
  let shell (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    (periodicAffineLowCutoffShellSource ν M scale origin F center (fun x => χ (chart.symm x)) u p (chart y, t))
  let leak := affineMetricLeakageFamilyTrace proj C G stretch
    (fun t => affineCompactBandDrift hK C (drift t)) U s (fun (_ : Unit) t => L (z t)) drift ()
  have hLeak : leak = affineMetricLeakageFamilyTrace proj C G stretch
      (fun t => affineCompactBandDrift hK C (drift t)) U s (fun (_ : Unit) t => L (z t)) drift () := rfl
  have hExactBalance (r : ℝ) (hr : r ∈ Ioo a b) : value b - value r =
      (∫ t in r..b, high t) + (∫ t in r..b, shell t) + ∫ t in r..b, leak t := by
    refine (hBalance r hr).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine congrArg₂ (· + ·) ?_ ?_
      · apply intervalIntegral.integral_congr
        intro t _
        rfl
      · apply intervalIntegral.integral_congr
        intro t _
        rfl
    · apply intervalIntegral.integral_congr
      intro t _
      simp only [leak, affineMetricLeakageFamilyTrace, stretch, proj, G, L, drift, clock] <;> rfl
  refine ⟨C, z, U, s, Ψ, value, high, shell, leak, ?_⟩
  refine ⟨hC, hzterm, hzC, hzband, hs, hU', hrep, ?_⟩
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hLeak, ?_⟩
  refine ⟨hExactBalance, hValueB, ?_⟩
  refine ⟨q, hq, hLower, hAfter, hWindow, ?_⟩
  have hwC : ContinuousOn w (Icc a b) := L.continuous.comp_continuousOn hzC
  have hwI : IntervalIntegrable (fun t => ‖w t‖ ^ 2) volume a b :=
    (hwC.norm.pow 2).intervalIntegrable_of_Icc hab.le
  exact (intervalIntegral.integral_mono_interval hq.1.le hq.2.le le_rfl
    (Eventually.of_forall fun t => sq_nonneg ‖w t‖) hwI).trans hEnergy

#print axioms SolvesOn.exists_recordedVelocity_affineAdjoint_threeWorkCrossing

end NavierStokes
