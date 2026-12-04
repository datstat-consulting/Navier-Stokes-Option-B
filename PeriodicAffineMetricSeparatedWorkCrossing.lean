import PeriodicAffineMetricThreeWorkCrossing
import IntervalWorkSplit
import MetricWeakSourceCrossing
import PeriodicAffineCutoffL2Bound
import PeriodicAffineMetricSourceLeakageContinuity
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
/-- A physical cutoff crossing detects high convection, cutoff-shell
    work, or metric/off-band leakage on its last half-frontier window. -/
theorem SolvesOn.exists_periodicAffine_metricDrift_separatedWork_crossing
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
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
      frontier ≤ |⟪v, affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z b)⟫_ℝ|) :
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
          (frontier / 4 ≤ |∫ t in r..b, high t| ∨
            frontier / 8 ≤ |∫ t in r..b, shell t| ∨
            frontier / 8 ≤ |∫ t in r..b, leak t|) := by
  classical
  intro L w G clock B χS W Vcut cutoffW q Fprime rem tail N
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  obtain ⟨U, Ψ, Ψ', f, s, hΨcont, hΨ'cont, hU, hΨ, hrep1, hcont, hhigh, hshell, hleak, hbalance⟩ :=
    hu.exists_periodicAffine_metricDrift_threeWorkBalance hK hν hM hab scale F center hclock hchart
      χ hχ hc A hA z hz hband C hC hD hE hbound hdiv Dop hDop hformula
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
  let residual (t : ℝ) := shell t + leak t
  have hresidual : ContinuousOn residual (Icc a b) := hshell.add hleak
  obtain ⟨cap, hcap, hsize⟩ := hu.exists_periodicAffine_cutoff_L2_bound
    scale F center hclock hchart χ hχ.continuous hc
  let c (t : ℝ) := ⟪U t, w t⟫_ℝ
  have hdecayC (t : ℝ) (ht : t ∈ Icc a b) : ‖c t‖ ≤ (cap * C₀) * Real.exp (-κ * (b - t)) := by
    have hL : ‖w t‖ ≤ ‖z t‖ := by
      simpa only [one_mul] using L.le_of_opNorm_le norm_affineEuclideanLeray_le_one (z t)
    have hsize' : ‖U t‖ ≤ cap := hsize t ht (U t) (hU t ht)
    have h := (abs_real_inner_le_norm (U t) (w t)).trans
      (mul_le_mul hsize' (hL.trans (hdecay t ht)) (norm_nonneg _) hcap.le)
    simpa only [c, Real.norm_eq_abs, mul_assoc] using h
  have hhitC : frontier ≤ |c b| := by
    apply hhit (U b)
    filter_upwards [hU b ⟨hab.le, le_rfl⟩] with y hy
    simpa only [Vcut, χS, chart.symm_apply_apply, W] using hy
  have hi : IntervalIntegrable high volume a b := hhigh.intervalIntegrable_of_Icc hab.le
  have hj : IntervalIntegrable residual volume a b := hresidual.intervalIntegrable_of_Icc hab.le
  have hsum (r : ℝ) (hr : r ∈ Ioo a b) : c b - c r = ∫ t in r..b, high t + residual t := by
    have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1.le
    have hh : IntervalIntegrable high volume r b := (hhigh.mono hsub).intervalIntegrable_of_Icc hr.2.le
    have hs : IntervalIntegrable shell volume r b := (hshell.mono hsub).intervalIntegrable_of_Icc hr.2.le
    have hl : IntervalIntegrable leak volume r b := (hleak.mono hsub).intervalIntegrable_of_Icc hr.2.le
    have hr' : IntervalIntegrable residual volume r b := (hresidual.mono hsub).intervalIntegrable_of_Icc hr.2.le
    rw [intervalIntegral.integral_add hh hr']
    change c b - c r = (∫ t in r..b, high t) + ∫ t in r..b, shell t + leak t
    rw [intervalIntegral.integral_add hs hl]
    have h := hbalance r hr
    linarith only [h]
  have hcross := exists_scalar_source_or_leakage_first_crossing hab hκ hfrontier
    (mul_pos hcap hC₀) c high residual hcont hdecayC hhitC hsum hi hj
  refine ⟨U, Ψ, Ψ', f, s, hΨcont, hΨ'cont, hU, hΨ, hrep1, hcont,
    hhigh, hshell, hleak, cap, hcap, ?_⟩
  rcases hcross with hreset | ⟨r, hr, hhalf, hafter, hwindow, hdet⟩
  · exact Or.inl hreset
  · refine Or.inr ⟨r, hr, hhalf, hafter, hwindow, ?_⟩
    rcases hdet with hhighWork | hresidualWork
    · exact Or.inl hhighWork
    · right
      have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1.le
      have hs : IntervalIntegrable shell volume r b := (hshell.mono hsub).intervalIntegrable_of_Icc hr.2.le
      have hl : IntervalIntegrable leak volume r b := (hleak.mono hsub).intervalIntegrable_of_Icc hr.2.le
      have hsplit := interval_work_sum_split hs hl hresidualWork
      simpa only [div_div, show (4 : ℝ) * 2 = 8 by norm_num] using hsplit

end NavierStokes
