import PeriodicAffineCutoffL2Bound
import HilbertRegisteredResidualCrossing

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- The actual cutoff state has a uniform norm cap, and any terminal hit
    for a representative transfers to that state. -/
theorem SolvesOn.periodicAffine_cutoff_state_bound_and_hit
    {T ν M origin a b frontier : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hab : a ≤ b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (U : ℝ → Packet) (φ : Packet)
    (hU : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (hhit : ∀ v : Packet,
      (∀ᵐ y ∂vol, v y = complexAffineVelocity (χ y • affineOneForm
        (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u (chart y, b))) →
      frontier ≤ |⟪v, φ⟫_ℝ|) :
    ∃ cap > (0 : ℝ), (∀ t ∈ Icc a b, ‖U t‖ ≤ cap) ∧ frontier ≤ |⟪U b, φ⟫_ℝ| := by
  obtain ⟨cap, hcap, hsize⟩ := hu.exists_periodicAffine_cutoff_L2_bound
    scale F center hclock hchart χ hχ hc
  refine ⟨cap, hcap, ?_, hhit (U b) (hU b ⟨hab, le_rfl⟩)⟩
  intro t ht
  apply hsize t ht (U t)
  filter_upwards [hU t ht] with y hy
  simpa only [chart.symm_apply_apply] using hy

end NavierStokes
