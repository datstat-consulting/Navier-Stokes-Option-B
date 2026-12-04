import PeriodicAffinePressureWeakPairing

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

set_option maxHeartbeats 6000000 in
/-- The cutoff pressure gradient does no integrated work against a
    time-dependent test represented by affine Leray adjoint packets. -/
theorem SolvesOn.integral_periodicCutoffPressure_lerayAdjoint_time_zero
    {T ν origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hab : a ≤ b) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Φ : V × ℝ → Space)
    (hΦ : ∀ t ∈ Icc a b, ∃ v : Packet, ∀ᵐ y ∂vol,
      (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint v y =
        complexAffineVelocity (Φ (y, t))) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let P := affinePressure clock center B p
    let Q : Pressure := fun z => χ (chart.symm z.1) * P z
    (∫ t in a..b, ∫ y : V, dotVelocity (Φ (y, t)) (spatialPressureGradient Q (chart y, t))) = 0 := by
  intro clock B P Q
  have hzero (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ y : V, dotVelocity (Φ (y, t)) (spatialPressureGradient Q (chart y, t))) = 0 := by
    obtain ⟨v, hv⟩ := hΦ t ht
    exact hu.integral_periodicCutoffPressure_lerayAdjoint_zero scale center F (hclock ht)
      χ hχ hc (fun y => Φ (y, t)) v hv
  calc
    _ = ∫ _t in a..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hzero t (by simpa only [uIcc_of_le hab] using ht)
    _ = 0 := by simp

end NavierStokes
