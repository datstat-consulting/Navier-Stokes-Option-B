import AffineCompactClassCommutatorBand
import FourierCompactAnnulus
import FourierInteriorFirstCrossing

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- A compact class of transposed drift detectors fixes a common annulus
    and a positive charge. A reset below the chosen frontier gives an
    earlier least crossing for a packet in the annulus outside the input band. -/
theorem exists_compactClass_commutator_annular_firstCrossing
    (A : Set Packet) (hA : IsCompact A) (K : Set V) (hK : IsCompact K)
    (hKzero : (0 : V) ∉ K)
    {δ E D H : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E) (hD : 0 < D) (hH : 0 ≤ H)
    (hDclass : ∀ d ∈ A, ‖d‖ ≤ D) :
    ∃ (J : Set V) (low high : ℝ), IsCompact J ∧ K ⊆ J ∧ 0 < low ∧ low ≤ high ∧
    J ⊆ {ξ : V | low ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ high} ∧
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∀ a b : ℝ, a < b → b - a ≤ H →
    ∀ {M B : ℝ}, 0 ≤ M → 0 ≤ B →
    ∀ (C : Packet →L[ℝ] Packet),
      (∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) →
    ∀ (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (U s w : ℝ → Packet),
      (∀ t ∈ Icc a b, ∀ i x, |ρ t i x| ≤ M) →
      (∀ t ∈ Icc a b, ∀ x, |schwartzDriftDivergence (ρ t) x| ≤ B) →
      (∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t)) →
      (∀ t ∈ Icc a b, w t ∈ packetFourierBand K) →
    let detector (t : ℝ) := physicalBesselSchwartzDrift 1 le_rfl (ρ t) (C (w t)) +
      schwartzRealL2Multiplier (schwartzDriftDivergence (ρ t)) (w t)
    let comm (t : ℝ) := ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t)
      (s t - C (P (U t)))), w t⟫_ℝ
    ContinuousOn comm (Icc a b) →
    (∀ t ∈ Icc a b, ‖U t - P (U t)‖ ≤ E) →
    (∀ t ∈ Icc a b, detector t ∈ A) →
    δ ≤ |∫ t in a..b, comm t| →
    ContinuousOn U (Icc a b) →
    ∀ frontier : ℝ, frontier ≤ (δ / (H + 1) / 2) / (4 * D) →
    (∀ ψ ∈ packetFourierBand (J ∩ Kᶜ), ‖ψ‖ = 1 → |⟪U a, ψ⟫_ℝ| < frontier) →
      ∃ t ∈ Ioo a b, ∃ ψ : Packet, ‖ψ‖ = 1 ∧
        ψ ∈ packetFourierBand (J ∩ Kᶜ) ∧
        |⟪U t, ψ⟫_ℝ| = frontier ∧ ∀ q ∈ Ico a t, |⟪U q, ψ⟫_ℝ| < frontier := by
  obtain ⟨J, hJ, hKJ, hJzero, hselect⟩ := exists_compactClass_commutator_paddedBand A hA K hK hKzero
    hδ hE hD hH hDclass
  obtain ⟨low, high, hlow, horder, hband⟩ := exists_frequency_annulus_of_isCompact hJ hJzero
  refine ⟨J, low, high, hJ, hKJ, hlow, horder, hband, ?_⟩
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P a b hab hlen M B hM hB C hC ρ U s w hρ hdiv hs hw detector comm hcomm hU hdet hcharge
    hUc frontier hfrontier hreset
  exact exists_earlier_packet_firstCrossing hfrontier (J ∩ Kᶜ) U hUc hreset
    (hselect a b hab hlen hM hB C hC ρ U s w hρ hdiv hs hw hcomm hU hdet hcharge)

end NavierStokes
