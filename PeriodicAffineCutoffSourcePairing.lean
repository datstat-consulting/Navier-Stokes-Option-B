import PeriodicAffineCutoffNonDriftSource
import PeriodicAffineCutoffDriftIntegrable
import PeriodicAffineCutoffNonPressureIntegrable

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

set_option maxHeartbeats 7000000 in
/-- On a regular chart slice, the tested nonpressure source splits
    into its non-drift source and the integrable Taylor transport. -/
theorem SolvesOn.periodicAffineLowCutoffNonDrift_integral_split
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
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B u
    let χS (x : Space) := χ (chart.symm x)
    let Vcut : Velocity := fun z => χS z.1 • W z
    let N := periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p
    let R := periodicAffineLowCutoffNonDriftSource ν M scale origin F center χS u p
    let U := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let low := parabolicAffineRemainderDrift scale (F t) U (center t)
    (∫ y : V, dotVelocity (Φ' y) (Vcut (chart y, t)) + dotVelocity (Φ y) (N (chart y, t))) =
      (∫ y : V, dotVelocity (Φ' y) (Vcut (chart y, t)) + dotVelocity (Φ y) (R (chart y, t))) -
        ∫ y : V, dotVelocity (Φ y) (spatialFDeriv Vcut (chart y, t) (χ y • low (chart y))) := by
  intro clock B W χS Vcut N R U low
  let d (y : V) := dotVelocity (Φ' y) (Vcut (chart y, t)) + dotVelocity (Φ y) (N (chart y, t))
  let tr (y : V) := dotVelocity (Φ y) (spatialFDeriv Vcut (chart y, t) (χ y • low (chart y)))
  let rest (y : V) := dotVelocity (Φ' y) (Vcut (chart y, t)) + dotVelocity (Φ y) (R (chart y, t))
  have hd : Integrable d := hu.integrable_periodicAffineLowCutoffNonPressure_movingTest hν hM hab scale F center
    hclock hchart χ hχ hc Φ Φ' hΦ hΦ' ht v hsol
  let w : Packet := (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint v
  have htr : Integrable tr := by
    have h := hu.integrable_periodicOneForm_cutoffDrift_pairing (M := M)
      scale center F (hclock ht) χ hχ hc Φ w hsol
    change Integrable (fun y : V => dotVelocity (Φ y)
      (fderiv ℝ (fun x : Space => χ (chart.symm x) • W (x, t)) (chart y) (χ y • low (chart y)))) at h
    exact h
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
  change (∫ y : V, d y) = (∫ y : V, rest y) - ∫ y : V, tr y
  linarith only [hsplit]

end NavierStokes
