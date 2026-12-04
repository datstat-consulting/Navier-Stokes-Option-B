import PeriodicRecordedAffineWeightedAnnularNormalized
import AffineCompactLinearMomentum
import PeriodicRecordedAffineAnnularPressurePacket

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The weighted pressure gradient has an exact packet on the cutoff
    chart. Its negative-order coordinate is killed by input-side Leray. -/
theorem exists_periodicTerminalWeightedAnnularCutoffPressure_packet
    (O : Finset WaveVector) (g : WaveVector → ℝ) (scale : ℝˣ) (origin t : ℝ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (u : Velocity)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    let B := parabolicFrame (fun _ => scale) F
    let c := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let Q : Pressure := fun z => χ (chart.symm z.1) *
      periodicTerminalWeightedAnnularPressure O g c (B t z.1 + center t)
    let σ := (scale : ℝ)⁻¹ ^ 2
    ∃ r : Packet,
      (∀ᵐ y ∂vol, r y = complexAffineVelocity ((-σ) • spatialPressureGradient Q (chart y, t))) ∧
      ∀ D : C³ ≃L[ℂ] C³,
        affineBesselLerayCoordinate D (negativeBesselSnapshot 3 (by norm_num) r) = 0 := by
  intro B c Q σ
  let q (x : Space) := Q (x, t)
  have hP : ContDiff ℝ ∞ (periodicTerminalWeightedAnnularPressure O g c) :=
    Complex.reCLM.contDiff.comp (smooth_scalarPolynomial O _)
  have hX : ContDiff ℝ ∞ (fun x : Space => B t x + center t) := (B t).contDiff.add contDiff_const
  have hq : ContDiff ℝ ∞ q := (hχ.comp chart.symm.contDiff).mul (hP.comp hX)
  have hqc : HasCompactSupport q := (hc.comp_homeomorph chart.symm.toHomeomorph).mul_right
  exact exists_affineCompactPressureGradient_packet q hq hqc σ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5700000 in
/-- Removing the represented stretch and diffusion from the derivative of
    the weighted annular packet gives the signed physical source on the
    same cutoff chart and with the same Fourier weights. -/
theorem exists_periodicTerminalWeightedAnnularCutoff_packet_source_split
    (ν M : ℝ) (scale : ℝˣ) (origin t : ℝ) (O : Finset WaveVector)
    (g dg : ℝ → WaveVector → ℝ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (u : Velocity) (U G : Packet) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let σ := (scale : ℝ)⁻¹ ^ 2
    let b (r : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock r))
    let F' (r : ℝ) := σ • (fderiv ℝ (b r) (center r)).comp (F r).toContinuousLinearMap
    let center' (r : ℝ) := σ • b r (center r)
    let B' (r : ℝ) := (scale : ℝ)⁻¹ • F' r
    let A (r : ℝ) := spatialTranspose (B r).toContinuousLinearMap
    let X (z : Spacetime) := B z.2 z.1 + center z.2
    let c (r : ℝ) := velocityFourierCoeff fun x => u (x, clock r)
    let v (r : ℝ) := periodicTerminalWeightedSectionRead O (g r) (c r)
    let p (r : ℝ) := periodicTerminalWeightedAnnularPressure O (g r) (c r)
    let W : Velocity := fun z => A z.2 (v z.2 (X z))
    let P : Pressure := fun z => p z.2 (X z)
    let χS := χ ∘ chart.symm
    let Wcut : Velocity := fun z => χS z.1 • W z
    let Q : Pressure := fun z => χS z.1 * P z
    let low := parabolicAffineRemainderDrift scale (F t) (b t) (center t)
    let cLow := fullConvection (velocityFourierCoeff (b t)) (c t)
    let high (x : Space) :=
      periodicTerminalWeightedSectionRead O (g t) (fullConvection (c t) (c t) - cLow) (X (x, t))
    let lowError (x : Space) := fderiv ℝ (v t) (X (x, t)) (b t (X (x, t))) -
      periodicTerminalWeightedSectionRead O (g t) cLow (X (x, t))
    let rate (x : Space) := periodicTerminalWeightedSectionRead O (dg t) (c t) (X (x, t))
    let R := periodicTerminalWeightedAnnularCutoffMomentum ν σ O g dg clock B center center' B' χS u
    (∀ᵐ y ∂vol, U y = complexAffineVelocity (Wcut (chart y, t))) →
    (∀ᵐ y ∂vol, G y = complexAffineVelocity (R (chart y, t))) →
    ∃ z₂ : Packet, RepresentsFourierSobolev 2 U z₂ ∧
      ∀ᵐ y ∂vol,
        (G - (affineFramePacketStretch (F t) (F' t) U +
          ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t)) z₂)) y =
        complexAffineVelocity
          (-(σ • spatialPressureGradient Q (chart y, t)) -
            spatialFDeriv Wcut (chart y, t) (χS (chart y) • low (chart y)) +
            affineLowFrequencyCutoffResidual (F t) ν σ χS W P low (chart y, t) -
            χS (chart y) • A t (σ • high (chart y)) +
            χS (chart y) • A t (σ • lowError (chart y)) + χS (chart y) • A t (rate (chart y))) := by
  intro clock B σ b F' center' B' A X c v p W P χS Wcut Q low cLow high lowError rate R hU hG
  let slice (x : Space) := Wcut (x, t)
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hX : ContDiff ℝ ∞ (fun x => X (x, t)) := by
    change ContDiff ℝ ∞ (fun x : Space => B t x + center t)
    exact (B t).contDiff.add contDiff_const
  have hV : ContDiff ℝ ∞ (v t) := smooth_periodicTerminalSectionRead O _
  have hW : ContDiff ℝ ∞ (fun x => W (x, t)) := (A t).contDiff.comp (hV.comp hX)
  have hSlice : ContDiff ℝ ∞ slice := hχS.smul hW
  have hcχS : HasCompactSupport χS := hc.comp_homeomorph chart.symm.toHomeomorph
  obtain ⟨z₂, hz₂, hL⟩ :=
    exists_affineCompactLinearMomentum ν (F t) (F' t) slice hSlice hcχS.smul_right U hU
  let linear := affineFramePacketStretch (F t) (F' t) U +
    ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t)) z₂
  refine ⟨z₂, hz₂, ?_⟩
  filter_upwards [Lp.coeFn_sub G linear, hG, hL] with y hSub hGy hLy
  change (G - linear) y = _
  rw [hSub, Pi.sub_apply, hGy]
  change linear y = complexAffineVelocity
    (spatialTranspose ((F t).symm.toContinuousLinearMap.comp (F' t)) (Wcut (chart y, t)) +
      ν • affineDiffusion (F t) Wcut (chart y, t)) at hLy
  rw [hLy]
  change complexAffineVelocityCLM _ - complexAffineVelocityCLM _ = complexAffineVelocityCLM _
  rw [← map_sub]
  congr 1
  have hR : R (chart y, t) =
      spatialTranspose ((F t).symm.toContinuousLinearMap.comp (F' t)) (Wcut (chart y, t)) +
        ν • affineDiffusion (F t) Wcut (chart y, t) - σ • spatialPressureGradient Q (chart y, t) -
        spatialFDeriv Wcut (chart y, t) (χS (chart y) • low (chart y)) +
        affineLowFrequencyCutoffResidual (F t) ν σ χS W P low (chart y, t) -
        χS (chart y) • A t (σ • high (chart y)) +
        χS (chart y) • A t (σ • lowError (chart y)) + χS (chart y) • A t (rate (chart y)) :=
    periodicTerminalWeightedAnnularCutoffMomentum_eq_normalized ν M scale origin O g dg F center
      χS hχS u (chart y) t
  rw [hR]
  all_goals abel

#print axioms exists_periodicTerminalWeightedAnnularCutoff_packet_source_split
#print axioms exists_periodicTerminalWeightedAnnularCutoffPressure_packet

end NavierStokes
