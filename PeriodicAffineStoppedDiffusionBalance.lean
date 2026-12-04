import PeriodicAffineComplexDriftAdjointBalance
import AffineBandDiffusionCancellation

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

set_option maxHeartbeats 15000000 in
/-- The physical cutoff balance with the stopped adjoint diffusion
    cancelled. Stretch, transport, and cutoff terms remain explicit. -/
theorem SolvesOn.exists_periodicAffine_stoppedDiffusion_adjointBalance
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
    (Dop Tdrift Rop : ℝ → Packet →L[ℝ] Packet)
    (hDop : ∀ t ∈ Icc a b, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (Dop t v) : Packet) ξ =
        ((ν * (-affineMetricDiffusionSymbol (euclideanPressureFrame (F t)) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ)
    (hformula : letI : CompleteSpace (packetFourierBand K) :=
        (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      ∀ t ∈ Icc a b, ∀ v, (A t).adjoint v = (packetFourierBand K).starProjection
        (Dop t ((packetFourierBand K).starProjection v) +
          affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
            (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
              (center t)).comp (F t).toContinuousLinearMap) ((packetFourierBand K).starProjection v) +
          Tdrift t ((packetFourierBand K).starProjection v) + Rop t ((packetFourierBand K).starProjection v))) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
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
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (chart y, t))) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ' (y, t)) =ᵐ[vol] (L ((A t).adjoint (z t)) : V → C³)) ∧
      (∀ t ∈ Icc a b, U t = (f t).toLp 2 vol ∧ RepresentsFourierSobolev 1 (U t) (s t)) ∧
      (∀ t ∈ Icc a b, RepresentsFourierSobolev 2 (U t) (schwartzOrderTwoCoordinate (f t))) ∧
      ContinuousOn (fun t => ⟪U t, w t⟫_ℝ) (Icc a b) ∧
      ∀ r ∈ Ioo a b,
        ⟪U b, w b⟫_ℝ - ⟪U r, w r⟫_ℝ = ∫ t in r..b,
          (⟪L (U t), P (affineFramePacketStretch (F t) (Fprime t) (z t) +
              Tdrift t (z t) + Rop t (z t))⟫_ℝ +
            ⟪affineFramePacketStretch (F t) (Fprime t) (U t), w t⟫_ℝ +
            (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (tail (chart y, t))) +
            ⟪U t, P (physicalBesselSchwartzDrift 1 le_rfl (q t) (C (P (w t))))⟫_ℝ +
            ⟪U t, P (schwartzRealL2Multiplier (schwartzDriftDivergence (q t)) (P (w t)))⟫_ℝ -
            ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t) (s t - C (P (U t)))), w t⟫_ℝ) := by
  classical
  intro L w clock B χS W Vcut cutoffW q Fprime rem tail
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  obtain ⟨U, Ψ, Ψ', f, s, hU, hΨ, hΨ', hrep1, hrep2, hcont, hweak⟩ :=
    hu.exists_periodicAffine_complexDrift_adjointBalance hK hν hM hab scale F center hclock hchart
      χ hχ hc A hA z hz hband C hC hD hE hbound hdiv
  refine ⟨U, Ψ, Ψ', f, s, hU, hΨ, hΨ', hrep1, hrep2, hcont, ?_⟩
  intro r hr
  rw [hweak r hr]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc a b := (Icc_subset_Icc_left hr.1.le)
    (by simpa only [uIcc_of_le hr.2.le] using ht)
  have hcancel := affineStoppedAdjoint_diffusion_cancel hK.isClosed.measurableSet (F t) ν
    (A t) (Dop t) (affineFramePacketStretch (F t) (Fprime t)) (Tdrift t) (Rop t)
    (hDop t ht') (hformula t ht') (U t) (schwartzOrderTwoCoordinate (f t)) (z t)
    (hrep2 t ht') (hband t ht')
  change ⟪A t (L (U t)), z t⟫_ℝ +
    ⟪ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t))
      (schwartzOrderTwoCoordinate (f t)), w t⟫_ℝ =
    ⟪L (U t), P (affineFramePacketStretch (F t) (Fprime t) (z t) +
      Tdrift t (z t) + Rop t (z t))⟫_ℝ at hcancel
  linarith only [hcancel]

end NavierStokes
