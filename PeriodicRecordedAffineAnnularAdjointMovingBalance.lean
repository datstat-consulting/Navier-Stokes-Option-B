import PeriodicRecordedAffineAnnularNonPressureSource
import PeriodicRecordedAffineAnnularNormalizedMomentum
import PeriodicRecordedAffineAnnularRawAdjointBalance
import PeriodicRecordedAffineAnnularPressureGauge
import AffineProjectedAdjointContinuumTest
import AffinePeriodicFrameRegularity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ _
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem dotVelocity_add_right_terminal (v w z : Space) :
    dotVelocity v (w + z) = dotVelocity v w + dotVelocity v z := by
  simp only [dotVelocity, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dotVelocity_smul_right_terminal (r : ℝ) (v w : Space) :
    dotVelocity v (r • w) = r * dotVelocity v w := by
  simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem terminal_cutoffSource_addPressure (stretch diffusion pressure drift shell high low : Space) :
    stretch + diffusion - pressure - drift + shell + high + low + pressure =
      stretch + diffusion - drift + shell + high + low := by
  abel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6800000 in
/-- The actual compact-band adjoint tests the annular cutoff momentum.
    Its equality holds on each terminal subinterval of the same chart. -/
theorem SolvesOn.exists_periodicTerminalAnnular_cutoff_projectedAdjoint_trajectory
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a < b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b)) (z : ℝ → Packet)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let B := parabolicFrame (fun _ => scale) F
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center B (periodicTerminalAnnularForward O u)
    let Vcut (q : V × ℝ) := χS (chart q.1) • W (chart q.1, q.2)
    let N := periodicTerminalAnnularCutoffNonPressureSource ν M scale origin O F center χS u
    ∃ (U : ℝ → Packet) (Ψ Ψ' : V × ℝ → C³),
      ContinuousOn U (Icc a b) ∧ ContinuousOn Ψ (univ ×ˢ Icc a b) ∧ ContinuousOn Ψ' (univ ×ˢ Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (y, t))) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ' (y, t)) =ᵐ[vol] (L ((A t).adjoint (z t)) : V → C³)) ∧
      ContinuousOn (fun t => ∫ y : V,
        dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (y, t)) +
          dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (N (chart y, t))) (Icc a b) ∧
      ∀ q ∈ Icc a b,
        ⟪U b, w b⟫_ℝ - ⟪U q, w q⟫_ℝ =
          ∫ t in q..b, ∫ y,
            (dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (y, t)) +
              dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (N (chart y, t))) := by
  intro L w B χS W Vcut N
  let J := Icc a b
  let clock := physicalTime scale origin
  let σ := (scale : ℝ)⁻¹ ^ 2
  let low (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
  let F' (t : ℝ) := σ • (fderiv ℝ (low t) (center t)).comp (F t).toContinuousLinearMap
  let center' (t : ℝ) := σ • low t (center t)
  let B' (t : ℝ) := (scale : ℝ)⁻¹ • F' t
  let R := periodicTerminalAnnularCutoffSplitSource ν σ O clock B center center' B' low χS u
  let Q : Pressure := fun q => χS q.1 * affinePressure clock center B (periodicTerminalAnnularForwardPressure O u) q
  obtain ⟨U, Ψ, Ψ', hU, hΨ, hΨ', hUrep, hRep, hRep', hSol, hGint, hWorkCont, hWeak⟩ :=
    hu.exists_periodicTerminalAnnular_cutoff_rawAdjoint_trajectory hK hν hM hab scale O F center
      hclock hchart χ hχ hc A hA z hz hband
  let Φ (q : V × ℝ) := complexPacketRealVelocity (Ψ q)
  let Φ' (q : V × ℝ) := complexPacketRealVelocity (Ψ' q)
  let g (q : V × ℝ) := dotVelocity (Φ' q) (Vcut q) + dotVelocity (Φ q) (R (chart q.1, q.2))
  let work (t : ℝ) := ∫ y : V,
    dotVelocity (Φ' (y, t)) (Vcut (y, t)) + dotVelocity (Φ (y, t)) (N (chart y, t))
  have hPoint (t : ℝ) (htJ : t ∈ J) : (∫ y : V, g (y, t)) = work t := by
    let pWork (y : V) := dotVelocity (Φ (y, t)) (spatialPressureGradient Q (chart y, t))
    have hRepAffine : (fun y => Ψ (y, t)) =ᵐ[vol]
        ((affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint (w t) : V → C³) := by
      rw [hSol t htJ]
      exact hRep t htJ
    have hP := integrable_and_integral_periodicTerminalAnnularCutoffPressure_zero O scale origin t F center u
      χ hχ hc (affineFrameInverseTranspose (F t)) (w t) (fun y => Ψ (y, t)) hRepAffine
    have hPInt : Integrable pWork := hP.1
    have hPZero : ∫ y, pWork y = 0 := hP.2
    have hGInt : Integrable (fun y : V => g (y, t)) := hGint t htJ
    have hEq (y : V) : dotVelocity (Φ' (y, t)) (Vcut (y, t)) + dotVelocity (Φ (y, t)) (N (chart y, t)) =
        g (y, t) + σ * pWork y := by
      let x := (chart y, t)
      let e := F t
      let P := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
      let cut : Velocity := fun q => χS q.1 • W q
      let drift := parabolicAffineRemainderDrift scale e (low t) (center t)
      let stre := spatialTranspose (e.symm.toContinuousLinearMap.comp (F' t)) (cut x)
      let diff := ν • affineDiffusion e cut x
      let grad := σ • spatialPressureGradient Q x
      let dr := spatialFDeriv cut x (χS x.1 • drift x.1)
      let shell := affineLowFrequencyCutoffResidual e ν σ χS W P drift x
      let high := periodicTerminalAnnularCutoffHigh M scale origin O F center χS u x
      let err := periodicTerminalAnnularCutoffLowError M scale origin O F center χS u x
      have hNorm : R x = stre + diff - grad - dr + shell + high + err :=
        periodicTerminalAnnularCutoffSplitSource_eq_normalized ν M scale origin O F center χS
          (hχ.comp chart.symm.contDiff) u x
      have hAdd : R x + grad = N x :=
        (congrArg (fun v : Space => v + grad) hNorm).trans
          (terminal_cutoffSource_addPressure stre diff grad dr shell high err)
      let v := dotVelocity (Φ' (y, t)) (Vcut (y, t))
      change v + dotVelocity (Φ (y, t)) (N x) =
        v + dotVelocity (Φ (y, t)) (R x) + σ * dotVelocity (Φ (y, t)) (spatialPressureGradient Q x)
      rw [← hAdd]
      have hDot := dotVelocity_add_right_terminal (Φ (y, t)) (R x) grad
      have hScale := dotVelocity_smul_right_terminal σ (Φ (y, t)) (spatialPressureGradient Q x)
      exact (congrArg (fun r : ℝ => v + r) (hDot.trans (congrArg (fun r : ℝ =>
        dotVelocity (Φ (y, t)) (R x) + r) hScale))).trans (add_assoc _ _ _).symm
    change (∫ y, g (y, t)) =
      ∫ y, dotVelocity (Φ' (y, t)) (Vcut (y, t)) + dotVelocity (Φ (y, t)) (N (chart y, t))
    rw [show (fun y : V => dotVelocity (Φ' (y, t)) (Vcut (y, t)) +
      dotVelocity (Φ (y, t)) (N (chart y, t))) = _ from funext hEq]
    rw [integral_add hGInt (hPInt.const_mul σ), integral_const_mul, hPZero, mul_zero, add_zero]
  refine ⟨U, Ψ, Ψ', hU, hΨ, hΨ', hUrep, hRep, hRep', hWorkCont.congr (fun t ht => (hPoint t ht).symm), ?_⟩
  intro q hq
  rw [hWeak q hq]
  apply intervalIntegral.integral_congr
  intro t ht
  have htJ : t ∈ J := (Icc_subset_Icc_left hq.1) (by simpa only [uIcc_of_le hq.2] using ht)
  exact hPoint t htJ

#print axioms SolvesOn.exists_periodicTerminalAnnular_cutoff_projectedAdjoint_trajectory

end NavierStokes
