import AffineBandDriftLeakage

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxHeartbeats 5000000 in
/-- The exact off-band drift formula applies to the coordinate operator
    selected by any annular generator, not only to one particular choice. -/
theorem compactBand_physicalDrift_leakage_for_coordinate {K : Set V} (hK : IsCompact K)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∀ (ρ : Fin 3 → 𝓢(V, ℝ)) (u z : Packet), RepresentsFourierSobolev 1 u z →
      RepresentsFourierSobolev 1 (u - P u) (z - C (P u)) ∧
      P (physicalBesselSchwartzDrift 1 le_rfl ρ z) =
        P (physicalBesselSchwartzDrift 1 le_rfl ρ (C (P u))) +
        P (physicalBesselSchwartzDrift 1 le_rfl ρ (z - C (P u))) := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  obtain ⟨C₀, hC₀, hleak⟩ := exists_compactBand_physicalDrift_leakage hK
  intro ρ u z hz
  have hP : P = (packetFourierBand K).starProjection := rfl
  have hband : P u ∈ packetFourierBand K := (packetFourierBand K).starProjection_apply_mem u
  have hsame : C₀ (P u) = C (P u) := (hC₀ _ hband).unique (hC _ hband)
  have h := hleak ρ u z hz
  rw [← hP, hsame] at h
  exact h

end NavierStokes
