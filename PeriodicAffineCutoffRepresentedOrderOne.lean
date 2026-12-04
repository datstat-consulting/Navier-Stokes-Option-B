import PeriodicAffineCutoffOrderOneContinuity
import PeriodicAffineCutoffSchwartz

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000 in
/-- Every order-one coordinate representing the physical cutoff field is
    continuous, including coordinates selected pointwise in a weak balance. -/
theorem SolvesOn.continuousOn_periodicAffine_cutoff_representedOrderOne
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (U s : ℝ → Packet)
    (hU : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (hs : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t)) :
    ContinuousOn s (Icc a b) := by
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
  have hUeq (t : ℝ) (ht : t ∈ Icc a b) : U t = (f t).toLp 2 vol := by
    apply Lp.ext
    filter_upwards [hU t ht, (f t).coeFn_toLp 2 vol] with y hUy hfy
    exact hUy.trans ((hf t ht y).symm.trans hfy.symm)
  exact hu.continuousOn_periodicAffine_cutoff_orderOneCoordinate scale F center hclock hchart χ hχ hc
    f U s hf hUeq hs

end NavierStokes
