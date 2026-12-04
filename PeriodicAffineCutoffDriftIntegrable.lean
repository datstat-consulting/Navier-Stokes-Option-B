import PeriodicAffineCutoffSchwartz
import AffineResidualBridge

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 6000000 in
/-- The actual cutoff Taylor transport has an integrable physical
    pairing with every real field represented by an L² packet. -/
theorem SolvesOn.integrable_periodicOneForm_cutoffDrift_pairing
    {T ν τ origin M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Φ : V → Space) (v : Packet) (hv : ∀ᵐ y ∂vol, v y = complexAffineVelocity (Φ y)) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W (x : Space) := affineOneForm clock center B u (x, τ)
    let cutoffW (x : Space) := χ (chart.symm x) • W x
    let low := parabolicAffineRemainderDrift scale (F τ)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock τ))) (center τ)
    Integrable (fun y : V => dotVelocity (Φ y)
      (fderiv ℝ cutoffW (chart y) (χ y • low (chart y)))) := by
  intro clock B W cutoffW low
  let q := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F τ) (center τ)
    (fun x => u (x, clock τ))
  obtain ⟨f, _hf, htransport⟩ := hu.exists_periodicOneForm_cutoffSchwartzTransport
    scale center F ht χ hχ hc
  let t : Packet := (schwartzDriftTransport q f).toLp 2 vol
  have hi : Integrable (fun y : V => (⟪t y, v y⟫_ℂ).re) :=
    Complex.reCLM.integrable_comp (L2.integrable_inner t v)
  have hae : (fun y : V => (⟪t y, v y⟫_ℂ).re) =ᵐ[vol] fun y =>
      dotVelocity (Φ y) (fderiv ℝ cutoffW (chart y) (χ y • low (chart y))) := by
    filter_upwards [(schwartzDriftTransport q f).coeFn_toLp 2 vol, hv] with y hty hvy
    change (⟪t y, v y⟫_ℂ).re = _
    rw [hty, htransport y, hvy, re_inner_complexAffineVelocity]
  exact hi.congr hae

end NavierStokes
