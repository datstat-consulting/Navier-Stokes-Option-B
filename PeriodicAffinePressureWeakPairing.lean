import PeriodicAffinePressureTest
import AffineResidualBridge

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

set_option maxHeartbeats 6000000 in
/-- A real chart test represented by an affine Leray adjoint packet has
    zero physical integral against the actual cutoff pressure gradient. -/
theorem SolvesOn.integral_periodicCutoffPressure_lerayAdjoint_zero
    {T ν τ origin : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Φ : V → Space) (v : Packet)
    (hΦ : ∀ᵐ y ∂vol,
      (affinePhysicalLeray (affineFrameInverseTranspose (F τ))).adjoint v y =
        complexAffineVelocity (Φ y)) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let P := affinePressure clock center B p
    let Q : Pressure := fun z => χ (chart.symm z.1) * P z
    (∫ y : V, dotVelocity (Φ y) (spatialPressureGradient Q (chart y, τ))) = 0 := by
  intro clock B P Q
  obtain ⟨φ, g, _hφ, hg, hzero⟩ :=
    hu.exists_periodicCutoffPressure_lerayAdjoint_pairing_zero scale center F ht χ hχ hc
  let w : Packet := (affinePhysicalLeray (affineFrameInverseTranspose (F τ))).adjoint v
  have hpair : ⟪g.toLp 2 vol, w⟫_ℝ = 0 := hzero v
  change (⟪g.toLp 2 vol, w⟫_ℂ).re = 0 at hpair
  have hEq : (⟪g.toLp 2 vol, w⟫_ℂ).re =
      ∫ y : V, dotVelocity (Φ y) (spatialPressureGradient Q (chart y, τ)) := by
    calc
      _ = ∫ y : V, (⟪(g.toLp 2 vol) y, w y⟫_ℂ).re := by
        rw [L2.inner_def]
        exact (integral_re (𝕜 := ℂ) (L2.integrable_inner (g.toLp 2 vol) w)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [g.coeFn_toLp 2 vol, hΦ] with y hgy hwy
        change (⟪(g.toLp 2 vol) y, w y⟫_ℂ).re = _
        rw [hgy, hg y, hwy, re_inner_complexAffineVelocity]
  rw [← hEq]
  exact hpair

end NavierStokes
