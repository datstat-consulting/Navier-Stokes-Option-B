import AffineBandDriftAdjoint

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 5000000 in
/-- Transposing the full projected transport keeps both the cutoff
    divergence and the transport of the off-band packet. -/
theorem compactBand_physicalDrift_transposition {K : Set V} (hK : IsCompact K)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∀ (u z v : Packet), RepresentsFourierSobolev 1 u z →
      ⟪P (physicalBesselSchwartzDrift 1 le_rfl ρ z), v⟫_ℝ =
        -⟪u, P (physicalBesselSchwartzDrift 1 le_rfl ρ (C (P v)))⟫_ℝ -
         ⟪u, P (schwartzRealL2Multiplier (schwartzDriftDivergence ρ) (P v))⟫_ℝ +
         ⟪P (physicalBesselSchwartzDrift 1 le_rfl ρ (z - C (P u))), v⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  intro u z v hz
  obtain ⟨_, hleak⟩ := compactBand_physicalDrift_leakage_for_coordinate hK C hC ρ u z hz
  have hpair := compactBand_physicalDrift_adjoint_pairing hK C hC ρ hM hB hρ hdiv u v
  rw [hleak, inner_add_left, hpair]

end NavierStokes
