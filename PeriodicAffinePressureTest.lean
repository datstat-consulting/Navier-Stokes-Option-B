import PeriodicAffineCutoffPressure

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- The cutoff pressure gradient pairs to zero against every test in
    the range of the affine Leray adjoint. -/
theorem SolvesOn.exists_periodicCutoffPressure_lerayAdjoint_pairing_zero
    {T ν τ origin : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let P := affinePressure clock center B p
    let Q : Pressure := fun z => χ (chart.symm z.1) * P z
    ∃ (φ : 𝓢(V, ℂ)) (g : 𝓢(V, C³)),
      (∀ y, φ y = (Q (chart y, τ) : ℂ)) ∧
      (∀ y, g y = complexAffineVelocity (spatialPressureGradient Q (chart y, τ))) ∧
      ∀ v : Packet,
        ⟪g.toLp 2 (volume : Measure V),
          (affinePhysicalLeray (affineFrameInverseTranspose (F τ))).adjoint v⟫_ℝ = 0 := by
  intro clock B P Q
  obtain ⟨φ, g, hφ, hg, hzero⟩ :=
    hu.exists_periodicCutoffPressure_affineLeray_zero scale center F ht χ hχ hc
  refine ⟨φ, g, hφ, hg, ?_⟩
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hpair := congrArg (fun w : Packet => ⟪w, v⟫_ℝ) hzero
  simpa only [inner_zero_left] using hpair

end NavierStokes
