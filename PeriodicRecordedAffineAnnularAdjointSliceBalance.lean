import PeriodicRecordedAffineAnnularAdjointUncancelledSlice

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


/-- The pressure-free physical work of one cutoff-adjoint slice. -/
noncomputable def periodicTerminalAnnularCutoffNonPressurePairing
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (χ : V → ℝ) (u : Velocity)
    (Ψ Ψ' : V → C³) (t : ℝ) : ℝ :=
  let χS (x : Space) := χ ((chart).symm x)
  let B := parabolicFrame (fun _ => scale) F
  let W := affineOneForm (physicalTime scale origin) center B (periodicTerminalAnnularForward O u)
  let N := periodicTerminalAnnularCutoffNonPressureSource ν M scale origin O F center χS u
  ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ' y)) (χS (chart y) • W (chart y, t)) +
    dotVelocity (complexPacketRealVelocity (Ψ y)) (N (chart y, t))

/-- The shell, projected high force and low commutator tested on that slice. -/
noncomputable def periodicTerminalAnnularCutoffTailPairing_with_driftCutoff
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (χ ζ : V → ℝ) (u : Velocity)
    (Ψ : V → C³) (t : ℝ) : ℝ :=
  let χS (x : Space) := χ ((chart).symm x)
  let ζS (x : Space) := ζ ((chart).symm x)
  let B := parabolicFrame (fun _ => scale) F
  let clock := physicalTime scale origin
  let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
  let pressure := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
  let drift := parabolicAffineRemainderDrift scale (F t)
    (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
  ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
    (affineLowFrequencyCutoffResidualWithDriftCutoff (F t) ν ((scale : ℝ)⁻¹ ^ 2) χS ζS W pressure drift (chart y, t) +
      periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (chart y, t) +
      periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t))

noncomputable def periodicTerminalAnnularCutoffTailPairing
    (ν M : ℝ) (scale : ℝˣ) (origin : ℝ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (χ : V → ℝ) (u : Velocity)
    (Ψ : V → C³) (t : ℝ) : ℝ :=
  let χS (x : Space) := χ ((chart).symm x)
  let B := parabolicFrame (fun _ => scale) F
  let clock := physicalTime scale origin
  let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
  let pressure := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
  let drift := parabolicAffineRemainderDrift scale (F t)
    (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
  ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
    (affineLowFrequencyCutoffResidual (F t) ν ((scale : ℝ)⁻¹ ^ 2) χS W pressure drift (chart y, t) +
      periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (chart y, t) +
      periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Metric diffusion cancels the actual annular cutoff adjoint at a
    regular slice. The cutoff shell, projected high source, and low
    commutator remain together with the five signed leakage terms. -/
theorem periodicTerminalAnnular_cutoffAdjoint_slice_balance_with_driftCutoff
    {K : Set V} (hK : IsCompact K) (ν M origin t : ℝ) (scale : ℝˣ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (u : Velocity)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (ζ : V → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (A Dop C : Packet →L[ℝ] Packet) (U z : Packet) (Ψ Ψ' : V → C³)
    (hz : z ∈ packetFourierBand K)
    (hD : ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (Dop v) : Packet) ξ =
        ((ν * (-affineMetricDiffusionSymbol (affineEuclideanFrame (F t)) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ) :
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
    let G := affinePhysicalLeray (affineFrameInverseTranspose e)
    let tail (y : V) := affineLowFrequencyCutoffResidualWithDriftCutoff e ν ((scale : ℝ)⁻¹ ^ 2) χS ζS W pressure drift (chart y, t) +
      periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (chart y, t) +
      periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t)
    (∀ᵐ y ∂vol, U y = complexAffineVelocity (Vcut (chart y, t))) →
    ((fun y => Ψ y) =ᵐ[vol] (L z : V → C³)) →
    ((fun y => Ψ' y) =ᵐ[vol] (L (A.adjoint z) : V → C³)) →
    A.adjoint z = Dop z + P (L (-(G.adjoint (S.adjoint (L (P z)))) + G.adjoint (T.adjoint (L (P z))))) →
    Integrable (fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (tail y)) →
    ∃ s : Packet, RepresentsFourierSobolev 1 U s ∧
      periodicTerminalAnnularCutoffNonPressurePairing ν M scale origin O F center χ u Ψ Ψ' t =
      periodicTerminalAnnularCutoffTailPairing_with_driftCutoff ν M scale origin O F center χ ζ u Ψ t +
        affineMetricLeakageFamilyTrace P C (fun _ => G) (fun _ => S) (fun _ => T)
          (fun _ => U) (fun _ => s) (fun (_ : Unit) _ => L z) (fun _ => q) () t := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P e B clock χS ζS W pressure Vcut w₀ low drift strain F' q S T L G tail hU hΨ hΨ' hFormula hTail
  obtain ⟨s, s₂, hs, hs₂, hPhysical⟩ := periodicTerminalAnnular_cutoffAdjoint_uncancelled_slice_with_driftCutoff hK ν M origin t scale
    O F center u χ hχ hc ζ hζ hζc A C U z Ψ Ψ' hz hU hΨ hΨ' hTail
  have hCancellation := annularProjectedLinearWork_sub_off_eq_metricLeakage hK.isClosed.measurableSet
    (affineEuclideanFrame e) ν (affineFrameInverseTranspose e) A Dop S T C hD U s s₂ z hs₂ hz q t hFormula
  refine ⟨s, hs, ?_⟩
  unfold periodicTerminalAnnularCutoffNonPressurePairing periodicTerminalAnnularCutoffTailPairing_with_driftCutoff
  refine hPhysical.trans ?_
  exact congrArg (fun r : ℝ => (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) (tail y)) + r) hCancellation

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Metric diffusion cancels the actual annular cutoff adjoint at a
    regular slice. The cutoff shell, projected high source, and low
    commutator remain together with the five signed leakage terms. -/
theorem periodicTerminalAnnular_cutoffAdjoint_slice_balance
    {K : Set V} (hK : IsCompact K) (ν M origin t : ℝ) (scale : ℝˣ) (O : Finset WaveVector)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (u : Velocity)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A Dop C : Packet →L[ℝ] Packet) (U z : Packet) (Ψ Ψ' : V → C³)
    (hz : z ∈ packetFourierBand K)
    (hD : ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (Dop v) : Packet) ξ =
        ((ν * (-affineMetricDiffusionSymbol (affineEuclideanFrame (F t)) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ) :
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
    let G := affinePhysicalLeray (affineFrameInverseTranspose e)
    let tail (y : V) := affineLowFrequencyCutoffResidual e ν ((scale : ℝ)⁻¹ ^ 2) χS W pressure drift (chart y, t) +
      periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (chart y, t) +
      periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t)
    (∀ᵐ y ∂vol, U y = complexAffineVelocity (Vcut (chart y, t))) →
    ((fun y => Ψ y) =ᵐ[vol] (L z : V → C³)) →
    ((fun y => Ψ' y) =ᵐ[vol] (L (A.adjoint z) : V → C³)) →
    A.adjoint z = Dop z + P (L (-(G.adjoint (S.adjoint (L (P z)))) + G.adjoint (T.adjoint (L (P z))))) →
    Integrable (fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (tail y)) →
    ∃ s : Packet, RepresentsFourierSobolev 1 U s ∧
      periodicTerminalAnnularCutoffNonPressurePairing ν M scale origin O F center χ u Ψ Ψ' t =
      periodicTerminalAnnularCutoffTailPairing ν M scale origin O F center χ u Ψ t +
        affineMetricLeakageFamilyTrace P C (fun _ => G) (fun _ => S) (fun _ => T)
          (fun _ => U) (fun _ => s) (fun (_ : Unit) _ => L z) (fun _ => q) () t := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P e B clock χS W pressure Vcut w₀ low drift strain F' q S T L G tail hU hΨ hΨ' hFormula hTail
  obtain ⟨s, s₂, hs, hs₂, hPhysical⟩ := periodicTerminalAnnular_cutoffAdjoint_uncancelled_slice hK ν M origin t scale
    O F center u χ hχ hc A C U z Ψ Ψ' hz hU hΨ hΨ' hTail
  have hCancellation := annularProjectedLinearWork_sub_off_eq_metricLeakage hK.isClosed.measurableSet
    (affineEuclideanFrame e) ν (affineFrameInverseTranspose e) A Dop S T C hD U s s₂ z hs₂ hz q t hFormula
  refine ⟨s, hs, ?_⟩
  unfold periodicTerminalAnnularCutoffNonPressurePairing periodicTerminalAnnularCutoffTailPairing
  refine hPhysical.trans ?_
  exact congrArg (fun r : ℝ => (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) (tail y)) + r) hCancellation

#print axioms periodicTerminalAnnular_cutoffAdjoint_slice_balance_with_driftCutoff
#print axioms periodicTerminalAnnular_cutoffAdjoint_slice_balance

end NavierStokes
