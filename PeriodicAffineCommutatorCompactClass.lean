import AffineBandCommutatorDetectorCompactness
import PeriodicLowCutoffParameterCompactness

open MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

set_option maxHeartbeats 4000000 in
/-- The transposed physical cutoff commutators share a compact detector
    class on a fixed Fourier cutoff, with a uniform annular test cap. -/
theorem SolvesOn.exists_compact_periodicAffine_commutator_detectors
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    {K : Set V} (hK : IsCompact K)
    (M : ℝ) (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ w ∈ packetFourierBand K, RepresentsFourierSobolev 1 w (C w))
    {E cap : ℝ} (hcap : 0 ≤ cap) :
    ∃ D : Set Packet, IsCompact D ∧
      ∀ t ∈ Ico 0 T, ∀ scale ≥ (1 : ℝ), ∀ F : Space ≃L[ℝ] Space,
        ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
        ∀ center : Space, ∀ w ∈ packetFourierBand K, ‖w‖ ≤ cap →
          let ρ := periodicLowCutoffTaylorCoefficients χ hχ hc scale M F center
            (fun x => u (x, t))
          physicalBesselSchwartzDrift 1 le_rfl ρ (C w) +
            schwartzRealL2Multiplier (schwartzDriftDivergence ρ) w ∈ D := by
  obtain ⟨A, hA, hsupp, hcover⟩ :=
    hu.exists_compact_periodicLowCutoffTaylorCoefficients hν M χ hχ hc (E := E)
  obtain ⟨D, hD, hdet⟩ :=
    exists_compact_affineBand_commutator_detector hc hK hA hsupp C hC hcap
  refine ⟨D, hD, ?_⟩
  intro t ht scale hscale F hF hFi center w hw hnorm ρ
  exact hdet ρ (hcover t ht scale hscale F hF hFi center) w hw hnorm

end NavierStokes
