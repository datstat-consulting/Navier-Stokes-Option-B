import PeriodicAffineCutoffRawSourceIntegrable
import PeriodicAffineCutoffNonPressureSource
import PeriodicAffinePressureIntegrable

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

private theorem dot_add_right (v w z : Space) :
    dotVelocity v (w + z) = dotVelocity v w + dotVelocity v z := by
  simp [dotVelocity, mul_add, Finset.sum_add_distrib]

private theorem dot_smul_right (c : ℝ) (v w : Space) :
    dotVelocity v (c • w) = c * dotVelocity v w := by
  simp [dotVelocity, Finset.mul_sum, mul_left_comm]

set_option maxHeartbeats 2000000 in
/-- The tested source remaining after removal of the full cutoff-pressure
    gradient is integrable on every regular chart slice. -/
theorem SolvesOn.integrable_periodicAffineLowCutoffNonPressure_movingTest
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Φ Φ' : V → Space) (hΦ : ContinuousOn Φ (tsupport χ)) (hΦ' : ContinuousOn Φ' (tsupport χ))
    {t : ℝ} (ht : t ∈ Icc a b) (v : Packet)
    (hsol : ∀ᵐ y ∂vol,
      (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint v y = complexAffineVelocity (Φ y)) :
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let N := periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p
    Integrable (fun y : V => dotVelocity (Φ' y) (χS (chart y) • W (chart y, t)) +
      dotVelocity (Φ y) (N (chart y, t))) := by
  intro χS W N
  let σ := (scale : ℝ)⁻¹ ^ 2
  let P := affinePressure (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) p
  let Q : Pressure := fun z => χS z.1 * P z
  let R := periodicAffineLowCutoffMomentumSource ν M scale origin F center χS u p
  let Vcut (y : V) := χS (chart y) • W (chart y, t)
  let d (y : V) := dotVelocity (Φ' y) (Vcut y) + dotVelocity (Φ y) (R (chart y, t))
  let q (y : V) := dotVelocity (Φ y) (spatialPressureGradient Q (chart y, t))
  have hdint : Integrable d := hu.integrable_periodicAffineLowCutoffRaw_movingTest
    hν hM hab scale F center hclock hchart χ hχ hc Φ Φ' hΦ hΦ' ht
  obtain ⟨hqint, _hqzero⟩ := hu.integrable_and_integral_periodicCutoffPressure_lerayAdjoint_zero
    scale center F (hclock ht) χ hχ hc Φ v hsol
  change Integrable q at hqint
  have heq : (fun y : V => dotVelocity (Φ' y) (Vcut y) + dotVelocity (Φ y) (N (chart y, t))) =
      fun y => d y + σ * q y := by
    funext y
    have hs := periodicAffineLowCutoffMomentumSource_add_pressure ν M scale origin F center χS u p (chart y, t)
    change R (chart y, t) + σ • spatialPressureGradient Q (chart y, t) = N (chart y, t) at hs
    rw [← hs, dot_add_right, dot_smul_right σ (Φ y) (spatialPressureGradient Q (chart y, t))]
    dsimp only [d, q]
    ring
  rw [heq]
  exact hdint.add (hqint.const_mul σ)

end NavierStokes
