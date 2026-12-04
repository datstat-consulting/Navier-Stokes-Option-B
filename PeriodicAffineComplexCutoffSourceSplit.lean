import PeriodicAffineCutoffSourcePairing
import PeriodicAffineComplexMovingWeak
import PeriodicAffineCutoffSchwartz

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

private theorem dot_add_right (v w z : Space) :
    dotVelocity v (w + z) = dotVelocity v w + dotVelocity v z := by
  simp [dotVelocity, mul_add, Finset.sum_add_distrib]

private theorem dot_smul_right (c : ℝ) (v w : Space) :
    dotVelocity v (c • w) = c * dotVelocity v w := by
  simp [dotVelocity, Finset.mul_sum, mul_left_comm]

set_option maxHeartbeats 10000000 in
/-- The actual nonpressure cutoff momentum pairing with a complex
    affine-Leray adjoint test splits into non-drift and Taylor-drift work. -/
theorem SolvesOn.periodicAffineLowCutoffComplexNonDrift_integral_split
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Ψ Ψ' : V → C³) (hΨ : ContinuousOn Ψ (tsupport χ)) (hΨ' : ContinuousOn Ψ' (tsupport χ))
    {t : ℝ} (ht : t ∈ Icc a b) (v : Packet)
    (hsol : ∀ᵐ y ∂vol,
      (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint v y = Ψ y) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let χS (x : Space) := χ (chart.symm x)
    let Vcut : Velocity := fun z => χS z.1 • W z
    let N := periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p
    let R := periodicAffineLowCutoffNonDriftSource ν M scale origin F center χS u p
    let U := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let low := parabolicAffineRemainderDrift scale (F t) U (center t)
    Integrable (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ' y)) (Vcut (chart y, t)) +
      dotVelocity (complexPacketRealVelocity (Ψ y)) (R (chart y, t))) ∧
    (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ' y)) (Vcut (chart y, t)) +
      dotVelocity (complexPacketRealVelocity (Ψ y)) (N (chart y, t))) =
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ' y)) (Vcut (chart y, t)) +
        dotVelocity (complexPacketRealVelocity (Ψ y)) (R (chart y, t))) -
        ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
          (spatialFDeriv Vcut (chart y, t) (χ y • low (chart y))) := by
  intro clock B W χS Vcut N R U low
  let Φ (y : V) := complexPacketRealVelocity (Ψ y)
  let Φ' (y : V) := complexPacketRealVelocity (Ψ' y)
  let raw := periodicAffineLowCutoffMomentumSource ν M scale origin F center χS u p
  let P := affinePressure clock center B p
  let Q : Pressure := fun z => χS z.1 * P z
  let σ := (scale : ℝ)⁻¹ ^ 2
  let d (y : V) := dotVelocity (Φ' y) (Vcut (chart y, t)) + dotVelocity (Φ y) (N (chart y, t))
  let rawWork (y : V) := dotVelocity (Φ' y) (Vcut (chart y, t)) + dotVelocity (Φ y) (raw (chart y, t))
  let pressureWork (y : V) := dotVelocity (Φ y) (spatialPressureGradient Q (chart y, t))
  let tr (y : V) := dotVelocity (Φ y) (spatialFDeriv Vcut (chart y, t) (χ y • low (chart y)))
  let rest (y : V) := dotVelocity (Φ' y) (Vcut (chart y, t)) + dotVelocity (Φ y) (R (chart y, t))
  have hΦ : ContinuousOn Φ (tsupport χ) := complexPacketRealVelocity.continuous.comp_continuousOn hΨ
  have hΦ' : ContinuousOn Φ' (tsupport χ) := complexPacketRealVelocity.continuous.comp_continuousOn hΨ'
  have hraw : Integrable rawWork := hu.integrable_periodicAffineLowCutoffRaw_movingTest
    hν hM hab scale F center hclock hchart χ hχ hc Φ Φ' hΦ hΦ' ht
  obtain ⟨hpressure, _⟩ := hu.integrable_and_integral_periodicCutoffPressure_complexAdjoint_zero
    scale center F (hclock ht) χ hχ hc Ψ v hsol
  change Integrable pressureWork at hpressure
  have hdEq : d = fun y => rawWork y + σ * pressureWork y := by
    funext y
    have hs := periodicAffineLowCutoffMomentumSource_add_pressure ν M scale origin F center χS u p (chart y, t)
    change raw (chart y, t) + σ • spatialPressureGradient Q (chart y, t) = N (chart y, t) at hs
    change dotVelocity (Φ' y) (Vcut (chart y, t)) + dotVelocity (Φ y) (N (chart y, t)) = _
    rw [← hs, dot_add_right, dot_smul_right σ]
    dsimp only [rawWork, pressureWork]
    ring
  have hd : Integrable d := by rw [hdEq]; exact hraw.add (hpressure.const_mul σ)
  let w : Packet := (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint v
  let q := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
    (fun x => u (x, clock t))
  obtain ⟨f, _hf, htransport⟩ := hu.exists_periodicOneForm_cutoffSchwartzTransport (M := M)
    scale center F (hclock ht) χ hχ hc
  let driftPacket : Packet := (schwartzDriftTransport q f).toLp 2 vol
  have htr : Integrable tr := by
    have hi : Integrable (fun y : V => (⟪driftPacket y, w y⟫_ℂ).re) :=
      Complex.reCLM.integrable_comp (L2.integrable_inner driftPacket w)
    have hae : (fun y : V => (⟪driftPacket y, w y⟫_ℂ).re) =ᵐ[vol] tr := by
      filter_upwards [(schwartzDriftTransport q f).coeFn_toLp 2 vol, hsol] with y hdy hwy
      rw [hdy, htransport y, hwy, re_inner_complexAffineVelocity_left]
      rfl
    exact hi.congr hae
  have hχS (y : V) : χS (chart y) = χ y := congrArg χ (chart.symm_apply_apply y)
  have heq : rest = d + tr := by
    funext y
    have hs := periodicAffineLowCutoffNonPressureSource_add_drift ν M scale origin F center χS u p (chart y, t)
    change N (chart y, t) + spatialFDeriv Vcut (chart y, t) (χS (chart y) • low (chart y)) =
      R (chart y, t) at hs
    rw [hχS] at hs
    change dotVelocity (Φ' y) (Vcut (chart y, t)) + dotVelocity (Φ y) (R (chart y, t)) = _
    rw [← hs, dot_add_right]
    dsimp only [d, tr, Pi.add_apply]
    ring
  have hsplit : (∫ y : V, rest y) = (∫ y : V, d y) + ∫ y : V, tr y := by
    rw [heq]
    simpa only [Pi.add_apply] using (integral_add hd htr)
  constructor
  · change Integrable rest
    rw [heq]
    exact hd.add htr
  · change (∫ y : V, d y) = (∫ y : V, rest y) - ∫ y : V, tr y
    linarith only [hsplit]

end NavierStokes
