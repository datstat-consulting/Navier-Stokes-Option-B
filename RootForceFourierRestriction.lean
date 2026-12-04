import AffineBesselTime
import PhaseSpaceCompactness

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- Frequency restriction commutes with the negative Bessel coordinate.
    The left side is the coordinate of the restricted physical force. -/
theorem negativeBesselSnapshot_fourier_restriction
    (s : ℝ) (hs : 0 ≤ s) {B : Set V} (hB : MeasurableSet B) (u : Packet) :
    negativeBesselSnapshot s hs (𝓕⁻ (cutoffL2 hB (𝓕 u : Packet)) : Packet) =
      cutoffL2 hB (negativeBesselSnapshot s hs u) := by
  let v : Packet := 𝓕⁻ (cutoffL2 hB (𝓕 u : Packet))
  have hfv : (𝓕 v : Packet) = cutoffL2 hB (𝓕 u : Packet) :=
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
  change negativeBesselSnapshot s hs v = _
  apply Lp.ext
  filter_upwards [represents_negativeBesselSnapshot s hs v, represents_negativeBesselSnapshot s hs u,
    ae_cutoffL2_eq hB (𝓕 u : Packet), ae_cutoffL2_eq hB (negativeBesselSnapshot s hs u)]
    with ξ hv hu hc hc'
  rw [hfv] at hv
  rw [hv, hc', hc]
  by_cases hξ : ξ ∈ B
  · rw [indicator_of_mem hξ, indicator_of_mem hξ, hu]
  · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, smul_zero]

end NavierStokes
