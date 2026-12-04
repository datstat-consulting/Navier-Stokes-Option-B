import AffineBandSchwartzDrift
import AffineBandlimitedHilbert

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

private theorem representsFourierSobolev_sub {s : ℝ} {u v z w : Packet}
    (hu : RepresentsFourierSobolev s u z) (hv : RepresentsFourierSobolev s v w) :
    RepresentsFourierSobolev s (u - v) (z - w) := by
  let F := Lp.fourierTransformₗᵢ V C³
  have hF : (𝓕 (u - v) : Packet) = 𝓕 u - 𝓕 v := by
    change F (u - v) = F u - F v
    rw [map_sub]
  change ∀ᵐ ξ ∂vol, (z - w) ξ = annularSobolevWeight s ξ • (𝓕 (u - v) : Packet) ξ
  rw [hF]
  filter_upwards [hu, hv, Lp.coeFn_sub z w, Lp.coeFn_sub (𝓕 u : Packet) (𝓕 v : Packet)]
    with ξ huξ hvξ hzw hFuv
  change (z - w) ξ = z ξ - w ξ at hzw
  change ((𝓕 u : Packet) - 𝓕 v) ξ = (𝓕 u : Packet) ξ - (𝓕 v : Packet) ξ at hFuv
  rw [hzw, hFuv, huξ, hvξ]
  exact (smul_sub (annularSobolevWeight s ξ) ((𝓕 u : Packet) ξ) ((𝓕 v : Packet) ξ)).symm

set_option maxHeartbeats 5000000 in
/-- The band and its complement retain their own positive Sobolev
    coordinates. Projecting the physical drift gives the exact band term
    plus the drift of the off-band coordinate. -/
theorem exists_compactBand_physicalDrift_leakage {K : Set V} (hK : IsCompact K) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∃ C : Packet →L[ℝ] Packet,
      (∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) ∧
      ∀ (ρ : Fin 3 → 𝓢(V, ℝ)) (u z : Packet), RepresentsFourierSobolev 1 u z →
        RepresentsFourierSobolev 1 (u - P u) (z - C (P u)) ∧
        P (physicalBesselSchwartzDrift 1 le_rfl ρ z) =
          P (physicalBesselSchwartzDrift 1 le_rfl ρ (C (P u))) +
          P (physicalBesselSchwartzDrift 1 le_rfl ρ (z - C (P u))) := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  obtain ⟨C, hC, _, _, _⟩ := exists_compactBand_schwartzDriftOperator hK
  refine ⟨C, hC, ?_⟩
  intro ρ u z hz
  have hband : P u ∈ packetFourierBand K := (packetFourierBand K).starProjection_apply_mem u
  refine ⟨representsFourierSobolev_sub hz (hC _ hband), ?_⟩
  simp only [map_sub]
  abel

end NavierStokes
