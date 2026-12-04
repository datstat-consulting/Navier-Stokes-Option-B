import PeriodicAffineCommonCutoffState

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- Two cutoff-state paths representing the same slices have identical
    L² states and identical order-one Fourier coordinates. -/
theorem cutoffState_and_coordinate_unique {I : Set ℝ}
    (U U₂ s v : ℝ → Packet) (field : ℝ → V → C³)
    (hU : ∀ t ∈ I, (U t : V → C³) =ᵐ[vol] field t)
    (hV : ∀ t ∈ I, (U₂ t : V → C³) =ᵐ[vol] field t)
    (hs : ∀ t ∈ I, RepresentsFourierSobolev 1 (U t) (s t))
    (hv : ∀ t ∈ I, RepresentsFourierSobolev 1 (U₂ t) (v t)) :
    ∀ t ∈ I, U t = U₂ t ∧ s t = v t := by
  intro t ht
  have hUV : U t = U₂ t := Lp.ext ((hU t ht).trans (hV t ht).symm)
  refine ⟨hUV, ?_⟩
  have hs' : RepresentsFourierSobolev 1 (U₂ t) (s t) := hUV ▸ hs t ht
  exact hs'.unique (hv t ht)

end NavierStokes
