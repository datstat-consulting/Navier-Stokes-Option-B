import ContinuousIntervalBalanceEndpoint
import PeriodicAffineMetricForcedNamedBalance
import PeriodicAffineNamedMetricLeakageContinuity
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
/-- The cutoff balance with the metric-projected dual generator, retaining
    affine cutoff, off-band leakage, physical source tail, and adjoint forcing. -/
theorem SolvesOn.exists_periodicAffine_metricDrift_forcedNamedTransposition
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
    (g : ℝ → Packet) (hg : ContinuousOn g (Icc a b)) (z : ℝ → Packet)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K)
    (hterminal : z b = 0)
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
              (fun x => u (x, physicalTime scale origin t)))).adjoint (L (P (z t))))))) :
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
        (∫ t in r..b, ⟪L (U t), g t⟫_ℝ) =
          ⟪U r, w r⟫_ℝ + (∫ t in r..b, leak t) + ∫ t in r..b, source t := by
  classical
  intro L w G clock B χS W Vcut cutoffW q Fprime rem tail
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  obtain ⟨U, Ψ, Ψ', f, s, hΨ, hΨ', hU, hrep, hrep', hrep1, hrep2, hcont, hweak⟩ :=
    hu.exists_periodicAffine_metricDrift_forcedNamedBalance hK hν hM hab scale F center
      hclock hchart χ hχ hc A hA g hg z hz hband C hC hD hE hbound hdiv Dop hDop hformula
  refine ⟨U, Ψ, Ψ', f, s, hΨ, hΨ', hU, hrep, hrep', hrep1, hrep2, hcont, ?_⟩
  intro leak source
  have hU' (t : ℝ) (ht : t ∈ Icc a b) : ∀ᵐ y ∂vol,
      U t y = complexAffineVelocity (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)) := by
    simpa only [Vcut, χS, W, clock, B, chart.symm_apply_apply] using hU t ht
  have hs' : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t) :=
    fun t ht => (hrep1 t ht).2
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hleak : ContinuousOn leak (Icc a b) :=
    hu.continuousOn_periodicAffine_namedMetricLeakage_family hK hν hM hab.le scale F center hclock hchart
      χ hχ hc C U s (fun _ : Unit => z) hU' hs' (fun _ => hzc) ()
  have hsource : ContinuousOn source (Icc a b) :=
    (hu.continuousOn_periodicAffine_nonDriftTail_work hν hM hab.le scale F center hclock hchart
      χ hχ hc Ψ hΨ).1
  have hUrep (t : ℝ) (ht : t ∈ Icc a b) : ∀ᵐ y ∂vol,
      U t y = complexAffineVelocity (χ (chart.symm (chart y)) • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)) := by
    simpa only [chart.symm_apply_apply] using hU' t ht
  have hUc : ContinuousOn U (Icc a b) :=
    hu.continuousOn_periodicAffine_cutoff_L2 scale F center hclock hchart χ hχ.continuous hc U hUrep
  have hforce : ContinuousOn (fun t => ⟪L (U t), g t⟫_ℝ) (Icc a b) :=
    (L.continuous.comp_continuousOn hUc).inner hg
  have hbalanceOn : ∀ r ∈ Ico a b,
      ⟪U b, w b⟫_ℝ - ⟪U r, w r⟫_ℝ =
        ∫ t in r..b, (leak t + source t) - ⟪L (U t), g t⟫_ℝ := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with heq | hlt
    · subst r
      exact continuous_intervalBalance_at_left hab (fun t => ⟪U t, w t⟫_ℝ)
        (fun t => (leak t + source t) - ⟪L (U t), g t⟫_ℝ)
        hcont ((hleak.add hsource).sub hforce) hweak
    · exact hweak r ⟨hlt, hr.2⟩
  refine ⟨hleak, hsource, ?_⟩
  intro r hr
  have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1
  have hiL : IntervalIntegrable leak volume r b :=
    (hleak.mono hsub).intervalIntegrable_of_Icc hr.2.le
  have hiS : IntervalIntegrable source volume r b :=
    (hsource.mono hsub).intervalIntegrable_of_Icc hr.2.le
  have hiF : IntervalIntegrable (fun t => ⟪L (U t), g t⟫_ℝ) volume r b :=
    (hforce.mono hsub).intervalIntegrable_of_Icc hr.2.le
  have hbal : ⟪U b, w b⟫_ℝ - ⟪U r, w r⟫_ℝ =
      ∫ t in r..b, (leak t + source t) - ⟪L (U t), g t⟫_ℝ := hbalanceOn r hr
  have hzero : ⟪U b, w b⟫_ℝ = 0 := by
    change ⟪U b, L (z b)⟫_ℝ = 0
    rw [hterminal, map_zero, inner_zero_right]
  rw [hzero, zero_sub, intervalIntegral.integral_sub (hiL.add hiS) hiF,
    intervalIntegral.integral_add hiL hiS] at hbal
  linarith only [hbal]

end NavierStokes
