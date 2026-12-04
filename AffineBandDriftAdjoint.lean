import AffineSobolevDriftAdjoint
import AffineBandDriftGeneratorLeakage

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
/-- The compressed forward drift pairs with the negative compressed test
    drift and the compressed cutoff-divergence multiplier. -/
theorem compactBand_physicalDrift_adjoint_pairing {K : Set V} (hK : IsCompact K)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∀ u v : Packet,
      ⟪P (physicalBesselSchwartzDrift 1 le_rfl ρ (C (P u))), v⟫_ℝ =
        -⟪u, P (physicalBesselSchwartzDrift 1 le_rfl ρ (C (P v)))⟫_ℝ -
         ⟪u, P (schwartzRealL2Multiplier (schwartzDriftDivergence ρ) (P v))⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  have hPadj : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hP (u v : Packet) : ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ := by
    calc
      ⟪P u, v⟫_ℝ = ⟪P.adjoint u, v⟫_ℝ := by rw [hPadj]
      _ = ⟪u, P v⟫_ℝ := ContinuousLinearMap.adjoint_inner_left P v u
  intro u v
  have hu : P u ∈ packetFourierBand K := (packetFourierBand K).starProjection_apply_mem u
  have hv : P v ∈ packetFourierBand K := (packetFourierBand K).starProjection_apply_mem v
  have h := real_inner_physicalBesselSchwartzDrift_adjoint ρ hM hB hρ hdiv (hC _ hu) (hC _ hv)
  calc
    _ = ⟪physicalBesselSchwartzDrift 1 le_rfl ρ (C (P u)), P v⟫_ℝ := hP _ _
    _ = -⟪P u, physicalBesselSchwartzDrift 1 le_rfl ρ (C (P v))⟫_ℝ -
        ⟪P u, schwartzRealL2Multiplier (schwartzDriftDivergence ρ) (P v)⟫_ℝ := h
    _ = _ := by rw [hP, hP]

end NavierStokes
