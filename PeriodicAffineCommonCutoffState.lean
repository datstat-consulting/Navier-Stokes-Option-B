import PeriodicAffineCutoffRepresentedOrderOne

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

set_option synthInstance.maxHeartbeats 1000000 in
/-- A regular cutoff chart supplies one state path and one order-one
    coordinate path, chosen independently of all adjoint tests. -/
theorem SolvesOn.exists_periodicAffine_cutoff_state_and_coordinate
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ U s : ℝ → Packet,
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity
        (χ y • affineOneForm (physicalTime scale origin) center
          (parabolicFrame (fun _ => scale) F) u (chart y, t))) ∧
      ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t) := by
  classical
  let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
  have hex (t : ℝ) : ∃ f : 𝓢(V, C³), t ∈ Icc a b →
      ∀ y, f y = complexAffineVelocity (χ y • W (chart y, t)) := by
    by_cases ht : t ∈ Icc a b
    · obtain ⟨f, hf, _⟩ := hu.exists_periodicOneForm_cutoffSchwartzTransport (M := M)
        scale center F (hclock ht) χ hχ hc
      refine ⟨f, fun _ y => ?_⟩
      simpa only [chart.symm_apply_apply] using hf y
    · exact ⟨0, fun ht' => (ht ht').elim⟩
  choose f hf using hex
  let U (t : ℝ) : Packet := (f t).toLp 2 vol
  let s (t : ℝ) : Packet := @schwartzOrderOneCoordinate C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) (f t)
  refine ⟨U, s, ?_, ?_⟩
  · intro t ht
    filter_upwards [(f t).coeFn_toLp 2 vol] with y hy
    exact hy.trans (hf t ht y)
  · intro t _
    exact @schwartz_represents_orderOneBesselCoordinate C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) (f t)

end NavierStokes
