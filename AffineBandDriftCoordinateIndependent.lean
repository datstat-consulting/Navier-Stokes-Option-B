import AffineDualDriftWork
import AffineBandlimitedRegularity

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The compressed drift is independent of how the Sobolev coordinate is
    extended away from the fixed Fourier band. -/
theorem affineCompactBandDrift_coordinate_independent {K : Set V} (hK : IsCompact K)
    (C₁ C₂ : Packet →L[ℝ] Packet)
    (hC₁ : ∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C₁ u))
    (hC₂ : ∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C₂ u))
    (ρ : Fin 3 → 𝓢(V, ℝ)) :
    affineCompactBandDrift hK C₁ ρ = affineCompactBandDrift hK C₂ ρ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  apply ContinuousLinearMap.ext
  intro u
  change P (physicalBesselSchwartzDrift 1 le_rfl ρ (C₁ (P u))) =
    P (physicalBesselSchwartzDrift 1 le_rfl ρ (C₂ (P u)))
  rw [(hC₁ (P u) ((packetFourierBand K).starProjection_apply_mem u)).unique
    (hC₂ (P u) ((packetFourierBand K).starProjection_apply_mem u))]

end NavierStokes

