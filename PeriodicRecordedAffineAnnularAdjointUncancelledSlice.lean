import PeriodicRecordedAffineAnnularNonPressureSource
import PeriodicAffineCutoffSchwartz
import PeriodicAffineAdjointDerivativePairing
import PeriodicAffineComplexStretchPairing
import PeriodicAffineComplexDiffusionPairing
import AffineSchwartzOrderOneCoordinate
import AffineSchwartzOrderTwoCoordinate
import AffineMetricProjectedLinearBalance
import AffineMetricLeakageFamilyTrace
import AffineDualDriftWork
import AffineNestedDriftCutoff

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "chart" => (EuclideanSpace.equiv (Fin 3) ℝ)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ _
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ _
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The linear work of the projected adjoint and the physical velocity,
    with the derivative integrated against the same Leray-projected test. -/
noncomputable def annularProjectedLinearWork (e : V ≃L[ℝ] V) (ν : ℝ)
    (A S T : Packet →L[ℝ] Packet) (U s₂ z : Packet) : ℝ :=
  let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
  ⟪A (L U), z⟫_ℝ + ⟪S U, L z⟫_ℝ + ⟪ν • affinePhysicalMetricDiffusion e s₂, L z⟫_ℝ -
    ⟪U, T.adjoint (L z)⟫_ℝ

/-- The drift work of the difference between the physical order-one
    coordinate and the compressed band coordinate. -/
noncomputable def annularOffBandDriftWork (P C : Packet →L[ℝ] Packet) (ρ : Fin 3 → 𝓢(V, ℝ))
    (U s z : Packet) : ℝ :=
  let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
  ⟪P (physicalBesselSchwartzDrift 1 le_rfl ρ (s - C (P U))), L z⟫_ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
/-- The packet cancellation expresses the named linear work and off-band
    drift as the five terms of the metric leakage. -/
theorem annularProjectedLinearWork_sub_off_eq_metricLeakage
    {K : Set V} (hK : MeasurableSet K) (e : V ≃L[ℝ] V) (ν : ℝ)
    (Gframe : C³ ≃L[ℂ] C³) (A Dop S T C : Packet →L[ℝ] Packet)
    (hD : ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (Dop v) : Packet) ξ = ((ν * (-affineMetricDiffusionSymbol e ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ)
    (U s s₂ z : Packet) (hs₂ : RepresentsFourierSobolev 2 U s₂) (hz : z ∈ packetFourierBand K)
    (ρ : Fin 3 → 𝓢(V, ℝ)) (t : ℝ)
    (hA : letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      let G := affinePhysicalLeray Gframe
      A.adjoint z = Dop z + P (L (-(G.adjoint (S.adjoint (L (P z)))) +
        G.adjoint (T.adjoint (L (P z)))))) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let G := affinePhysicalLeray Gframe
    annularProjectedLinearWork e ν A S T U s₂ z - annularOffBandDriftWork P C ρ U s z =
      affineMetricLeakageFamilyTrace P C (fun _ => G) (fun _ => S) (fun _ => T) (fun _ => U) (fun _ => s)
        (fun (_ : Unit) _ => L z) (fun _ => ρ) () t := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  intro P L G
  let off := annularOffBandDriftWork P C ρ U s z
  have h := affineMetricProjected_linearBalance hK e ν Gframe A Dop S T hD U s₂ z hs₂ hz hA
  have h' := congrArg (fun r : ℝ => r - off) h
  exact h'

private theorem terminalAnnular_integrable_inner_readout (r v : Packet)
    (real : V → Space) (Ψ : V → C³)
    (hr : ∀ᵐ y ∂vol, r y = complexAffineVelocity (real y))
    (hv : ∀ᵐ y ∂vol, v y = Ψ y) :
    Integrable (fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (real y)) ∧
      (∫ y, dotVelocity (complexPacketRealVelocity (Ψ y)) (real y)) = ⟪r, v⟫_ℝ := by
  have hi := (L2.integrable_inner (𝕜 := ℂ) r v).re
  have heq : (fun y => (⟪r y, v y⟫_ℂ).re) =ᵐ[vol]
      fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (real y) := by
    filter_upwards [hr, hv] with y hyr hyv
    rw [hyr, hyv, re_inner_complexAffineVelocity_left]
    rfl
  refine ⟨hi.congr heq, ?_⟩
  change _ = (⟪r, v⟫_ℂ).re
  rw [L2.inner_def]
  calc
    _ = ∫ y, (⟪r y, v y⟫_ℂ).re := integral_congr_ae heq.symm
    _ = _ := integral_re (𝕜 := ℂ) (L2.integrable_inner r v)

private theorem terminalAnnular_integral_linear_add_source
    (Φ : V → C³) (stretch diff drift tail : V → Space) (derivative : V → ℝ)
    (hDeriv : Integrable derivative)
    (hStretch : Integrable (fun y => dotVelocity (complexPacketRealVelocity (Φ y)) (stretch y)))
    (hDiff : Integrable (fun y => dotVelocity (complexPacketRealVelocity (Φ y)) (diff y)))
    (hDrift : Integrable (fun y => dotVelocity (complexPacketRealVelocity (Φ y)) (drift y)))
    (hTail : Integrable (fun y => dotVelocity (complexPacketRealVelocity (Φ y)) (tail y))) :
    (∫ y, derivative y + dotVelocity (complexPacketRealVelocity (Φ y)) (stretch y + diff y - drift y + tail y)) =
      (∫ y, derivative y) + (∫ y, dotVelocity (complexPacketRealVelocity (Φ y)) (stretch y)) +
        (∫ y, dotVelocity (complexPacketRealVelocity (Φ y)) (diff y)) -
        (∫ y, dotVelocity (complexPacketRealVelocity (Φ y)) (drift y)) +
        ∫ y, dotVelocity (complexPacketRealVelocity (Φ y)) (tail y) := by
  let f (r : V → Space) (y : V) := dotVelocity (complexPacketRealVelocity (Φ y)) (r y)
  have hEq (y : V) :
      dotVelocity (complexPacketRealVelocity (Φ y)) (stretch y + diff y - drift y + tail y) =
        f stretch y + f diff y - f drift y + f tail y := by
    simp only [dotVelocity, f, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [hEq]
  have hSD : Integrable (fun y => f stretch y + f diff y) := hStretch.add hDiff
  have hSDD : Integrable (fun y => f stretch y + f diff y - f drift y) := hSD.sub hDrift
  have hSDDT : Integrable (fun y => f stretch y + f diff y - f drift y + f tail y) := hSDD.add hTail
  have h₁ := integral_add hDeriv hSDDT
  have h₂ := integral_add hSDD hTail
  have h₃ := integral_sub hSD hDrift
  have h₄ := integral_add hStretch hDiff
  change (∫ y, derivative y + (f stretch y + f diff y - f drift y + f tail y)) =
    (∫ y, derivative y) + (∫ y, f stretch y) + (∫ y, f diff y) - (∫ y, f drift y) + ∫ y, f tail y
  rw [h₁, h₂, h₃, h₄]
  ring

private theorem terminalAnnular_cutoff_sobolev_transport
    (f : 𝓢(V, C³)) (U : Packet) (hU : U = f.toLp 2 vol) (ρ : Fin 3 → 𝓢(V, ℝ)) :
    ∃ s s₂ : Packet, RepresentsFourierSobolev 1 U s ∧ RepresentsFourierSobolev 2 U s₂ ∧
      RepresentsFourierSobolev 2 (f.toLp 2 vol) s₂ ∧
      physicalBesselSchwartzDrift 1 le_rfl ρ s = (schwartzDriftTransport ρ f).toLp 2 vol := by
  let s : Packet := @schwartzOrderOneCoordinate C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) f
  let s₂ : Packet := schwartzOrderTwoCoordinate f
  have hs : RepresentsFourierSobolev 1 (f.toLp 2 vol) s :=
    @schwartz_represents_orderOneBesselCoordinate C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) f
  have hs₂ : RepresentsFourierSobolev 2 (f.toLp 2 vol) s₂ := schwartz_represents_orderTwoBesselCoordinate f
  exact ⟨s, s₂, hU.symm ▸ hs, hU.symm ▸ hs₂, hs₂,
    physicalBesselSchwartzDrift_apply_schwartz le_rfl ρ f hs⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5200000 in
/-- Slice pairing of the annular adjoint with the actual physical terms before cancelling the packet generator. -/
theorem periodicTerminalAnnular_cutoffAdjoint_uncancelled_slice_with_driftCutoff
    {K : Set V} (hK : IsCompact K) (ν M origin t : ℝ) (scale : ℝˣ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (u : Velocity)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (ζ : V → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (A C : Packet →L[ℝ] Packet) (U z : Packet) (Ψ Ψ' : V → C³)
    (hz : z ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let e := F t
    let B := parabolicFrame (fun _ => scale) F
    let clock := physicalTime scale origin
    let χS (x : Space) := χ ((chart).symm x)
    let ζS (x : Space) := ζ ((chart).symm x)
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let pressure := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
    let Vcut : Velocity := fun q => χS q.1 • W q
    let w₀ (x : Space) := u (x, clock t)
    let low := periodicLowFrequencyVelocity M w₀
    let drift := parabolicAffineRemainderDrift scale e low (center t)
    let strain := fderiv ℝ low (center t)
    let F' := (scale : ℝ)⁻¹ ^ 2 • strain.comp e.toContinuousLinearMap
    let q := periodicLowCutoffTaylorCoefficients ζ hζ hζc scale M e (center t) w₀
    let S := affineFramePacketStretch e F'
    let T := affineCompactBandDrift hK C q
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let N := periodicTerminalAnnularCutoffNonPressureSource ν M scale origin O F center χS u
    let tail (y : V) := affineLowFrequencyCutoffResidualWithDriftCutoff e ν ((scale : ℝ)⁻¹ ^ 2) χS ζS W pressure drift (chart y, t) +
      periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (chart y, t) +
      periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t)
    (∀ᵐ y ∂vol, U y = complexAffineVelocity (Vcut (chart y, t))) →
    ((fun y => Ψ y) =ᵐ[vol] (L z : V → C³)) →
    ((fun y => Ψ' y) =ᵐ[vol] (L (A.adjoint z) : V → C³)) →
    Integrable (fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (tail y)) →
    ∃ s s₂ : Packet, RepresentsFourierSobolev 1 U s ∧ RepresentsFourierSobolev 2 U s₂ ∧
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ' y)) (Vcut (chart y, t)) +
        dotVelocity (complexPacketRealVelocity (Ψ y)) (N (chart y, t))) =
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) (tail y)) +
        (annularProjectedLinearWork (affineEuclideanFrame e) ν A S T U s₂ z - annularOffBandDriftWork P C q U s z) := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P e B clock χS ζS W pressure Vcut w₀ low drift strain F' q S T L N tail hU hΨ hΨ' hTail
  let cut (x : Space) := Vcut (x, t)
  let w := L z
  let R := spatialTranspose ((scale : ℝ)⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp (strain.comp e.toContinuousLinearMap)))
  let U₀ (x : Space) := W (x, t)
  have hPspace : ContDiff ℝ ∞ (fun x : Space => B t x + center t) := (B t).contDiff.add contDiff_const
  have hWs : ContDiff ℝ ∞ U₀ := (spatialTranspose (B t).toContinuousLinearMap).contDiff.comp
    ((smooth_periodicTerminalAnnularVelocity O w₀).comp hPspace)
  have hCut : ContDiff ℝ ∞ cut := (hχ.comp (chart).symm.contDiff).smul hWs
  obtain ⟨f, hf, hTransport⟩ := exists_periodicCutoffSchwartzTransport_with_driftCutoff scale M e (center t) w₀ χ hχ hc ζ hζ hζc U₀ hWs
  have hEqU : U = f.toLp 2 vol := by
    apply Lp.ext
    filter_upwards [hU, f.coeFn_toLp 2 vol] with y hy hfy
    rw [hy, hfy, hf y]
  obtain ⟨s, s₂, hs, hs₂, hS₂f, hBesselDr⟩ := terminalAnnular_cutoff_sobolev_transport f U hEqU q
  let D (y : V) := fderiv ℝ cut (chart y) (ζ y • drift (chart y))
  let dr : Packet := (schwartzDriftTransport q f).toLp 2 vol
  have hDrRead : ∀ᵐ y ∂vol, dr y = complexAffineVelocity (D y) :=
    ((schwartzDriftTransport q f).coeFn_toLp 2 vol).mono fun y hy => hy.trans (hTransport y)
  have hPa := terminalAnnular_integrable_inner_readout dr w D Ψ hDrRead hΨ.symm
  have hw : w ∈ packetFourierBand K := affinePhysicalLeray_mem_packetFourierBand _ K hz
  have hProj : P w = w := (Submodule.starProjection_eq_self_iff).mpr hw
  have hPself : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  let comm := P (physicalBesselSchwartzDrift 1 le_rfl q (s - C (P U)))
  have hDriftSplit : P dr = T U + comm := by
    have hcDrift : physicalBesselSchwartzDrift 1 le_rfl q s = dr := hBesselDr
    rw [← hcDrift]
    change P (physicalBesselSchwartzDrift 1 le_rfl q s) =
      P (physicalBesselSchwartzDrift 1 le_rfl q (C (P U))) +
      P (physicalBesselSchwartzDrift 1 le_rfl q (s - C (P U)))
    simp only [map_sub]
    abel
  have hDrift : (∫ y, dotVelocity (complexPacketRealVelocity (Ψ y)) (D y)) =
      ⟪U, T.adjoint w⟫_ℝ + ⟪comm, w⟫_ℝ := by
    rw [hPa.2]
    calc
      ⟪dr, w⟫_ℝ = ⟪P dr, w⟫_ℝ := by
        have hpr := ContinuousLinearMap.adjoint_inner_left P w dr
        rw [hPself, hProj] at hpr
        exact hpr.symm
      _ = _ := by
        rw [hDriftSplit, inner_add_left]
        exact congrArg (fun r : ℝ => r + ⟪comm, w⟫_ℝ) (ContinuousLinearMap.adjoint_inner_right T U w).symm
  have hDer := periodicAffine_cutoff_adjointDerivative_pairing U z A (fun y => cut (chart y)) Ψ' hU hΨ'
  have hDerInt := periodicAffine_cutoff_adjointDerivative_integrable U z A (fun y => cut (chart y)) Ψ' hU hΨ'
  have hSt := periodicAffine_complexStretch_pairing scale e strain U w (fun y => cut (chart y)) Ψ hU hΨ.symm
  have hDiffRaw := periodicAffine_complexDiffusion_pairing ν e cut hCut f hf s₂ w
    hS₂f Ψ hΨ.symm
  let Δ (y : V) := ν • affineDiffusion e Vcut (chart y, t)
  have hDiff : Integrable (fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (Δ y)) ∧
      (∫ y, dotVelocity (complexPacketRealVelocity (Ψ y)) (Δ y)) =
        ⟪ν • affinePhysicalMetricDiffusion (affineEuclideanFrame e) s₂, w⟫_ℝ := hDiffRaw
  have hNorm (y : V) : N (chart y, t) = R (cut (chart y)) + Δ y - D y + tail y := by
    have hR : spatialTranspose (e.symm.toContinuousLinearMap.comp F') = R := by
      unfold R F'
      rw [ContinuousLinearMap.comp_smul]
    let point := (chart y, t)
    let χwork := spatialFDeriv Vcut point (χS (chart y) • drift (chart y))
    let ζwork := spatialFDeriv Vcut point (ζS (chart y) • drift (chart y))
    let oldShell := affineLowFrequencyCutoffResidual e ν ((scale : ℝ)⁻¹ ^ 2) χS W pressure drift point
    let newShell := affineLowFrequencyCutoffResidualWithDriftCutoff e ν ((scale : ℝ)⁻¹ ^ 2) χS ζS W pressure drift point
    let high := periodicTerminalAnnularCutoffHigh M scale origin O F center χS u point
    let lowError := periodicTerminalAnnularCutoffLowError M scale origin O F center χS u point
    have hRaw : N (chart y, t) =
        spatialTranspose (e.symm.toContinuousLinearMap.comp F') (cut (chart y)) + Δ y -
          χwork + oldShell + high + lowError := rfl
    have hShift : -χwork + oldShell = -ζwork + newShell :=
      affineLowFrequencyCutoff_transport_add_shell_eq_of_driftCutoff
        e ν ((scale : ℝ)⁻¹ ^ 2) χS ζS W pressure drift point
    have hζval : (ζS (chart y) : ℝ) = ζ y := (chart).symm_apply_apply y ▸ rfl
    have hD : ζwork = D y := by
      dsimp only [ζwork, point, D, spatialFDeriv]
      rw [hζval]
    calc
      _ = R (cut (chart y)) + Δ y + (-χwork + oldShell) + high + lowError := by
        rw [hRaw, hR]
        abel
      _ = R (cut (chart y)) + Δ y + (-ζwork + newShell) + high + lowError := by rw [hShift]
      _ = _ := by
        rw [hD]
        change R (cut (chart y)) + Δ y + (-D y + newShell) + high + lowError =
          R (cut (chart y)) + Δ y - D y + (newShell + high + lowError)
        abel
  refine ⟨s, s₂, hs, hs₂, ?_⟩
  simp_rw [hNorm]
  rw [terminalAnnular_integral_linear_add_source Ψ (fun y => R (cut (chart y)))
    Δ D tail
    (fun y => dotVelocity (complexPacketRealVelocity (Ψ' y)) (cut (chart y)))
    hDerInt hSt.1 hDiff.1 hPa.1 hTail, hDer, hSt.2, hDiff.2, hDrift]
  let work := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) (tail y)
  let a := ⟪A (L U), z⟫_ℝ
  let b := ⟪S U, w⟫_ℝ
  let c := ⟪ν • affinePhysicalMetricDiffusion (affineEuclideanFrame e) s₂, w⟫_ℝ
  let tr := ⟪U, T.adjoint w⟫_ℝ
  let off := ⟪comm, w⟫_ℝ
  change a + b + c - (tr + off) + work = work + (a + b + c - tr - off)
  rw [sub_sub, add_comm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5200000 in
/-- Slice pairing of the annular adjoint with the actual physical terms before cancelling the packet generator. -/
theorem periodicTerminalAnnular_cutoffAdjoint_uncancelled_slice
    {K : Set V} (hK : IsCompact K) (ν M origin t : ℝ) (scale : ℝˣ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (u : Velocity)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A C : Packet →L[ℝ] Packet) (U z : Packet) (Ψ Ψ' : V → C³)
    (hz : z ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let e := F t
    let B := parabolicFrame (fun _ => scale) F
    let clock := physicalTime scale origin
    let χS (x : Space) := χ ((chart).symm x)
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let pressure := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
    let Vcut : Velocity := fun q => χS q.1 • W q
    let w₀ (x : Space) := u (x, clock t)
    let low := periodicLowFrequencyVelocity M w₀
    let drift := parabolicAffineRemainderDrift scale e low (center t)
    let strain := fderiv ℝ low (center t)
    let F' := (scale : ℝ)⁻¹ ^ 2 • strain.comp e.toContinuousLinearMap
    let q := periodicLowCutoffTaylorCoefficients χ hχ hc scale M e (center t) w₀
    let S := affineFramePacketStretch e F'
    let T := affineCompactBandDrift hK C q
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let N := periodicTerminalAnnularCutoffNonPressureSource ν M scale origin O F center χS u
    let tail (y : V) := affineLowFrequencyCutoffResidual e ν ((scale : ℝ)⁻¹ ^ 2) χS W pressure drift (chart y, t) +
      periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (chart y, t) +
      periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t)
    (∀ᵐ y ∂vol, U y = complexAffineVelocity (Vcut (chart y, t))) →
    ((fun y => Ψ y) =ᵐ[vol] (L z : V → C³)) →
    ((fun y => Ψ' y) =ᵐ[vol] (L (A.adjoint z) : V → C³)) →
    Integrable (fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (tail y)) →
    ∃ s s₂ : Packet, RepresentsFourierSobolev 1 U s ∧ RepresentsFourierSobolev 2 U s₂ ∧
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ' y)) (Vcut (chart y, t)) +
        dotVelocity (complexPacketRealVelocity (Ψ y)) (N (chart y, t))) =
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) (tail y)) +
        (annularProjectedLinearWork (affineEuclideanFrame e) ν A S T U s₂ z - annularOffBandDriftWork P C q U s z) := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P e B clock χS W pressure Vcut w₀ low drift strain F' q S T L N tail hU hΨ hΨ' hTail
  exact periodicTerminalAnnular_cutoffAdjoint_uncancelled_slice_with_driftCutoff hK ν M origin t scale
    O F center u χ hχ hc χ hχ hc A C U z Ψ Ψ' hz hU hΨ hΨ' hTail

#print axioms periodicTerminalAnnular_cutoffAdjoint_uncancelled_slice_with_driftCutoff
#print axioms annularProjectedLinearWork_sub_off_eq_metricLeakage
#print axioms periodicTerminalAnnular_cutoffAdjoint_uncancelled_slice

end NavierStokes
