import FourierUnionChargedPacket

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- A charged packet outside a closed radial annulus gives a unit charged
    packet supported strictly below or strictly above that annulus. -/
theorem exists_annularComplement_charged_packet
    (low high : ℝ) (u φ : Packet) {δ : ℝ} (hδ : 0 < δ)
    (hφnorm : ‖φ‖ = 1)
    (hφ : φ ∈ packetFourierBand {ξ : V | low ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ high}ᶜ)
    (hcharge : δ ≤ |⟪u, φ⟫_ℝ|) :
    ∃ ψ : Packet, ‖ψ‖ = 1 ∧
      (ψ ∈ packetFourierBand {ξ : V | ‖ξ‖ < low} ∨
       ψ ∈ packetFourierBand {ξ : V | high < ‖ξ‖}) ∧
      δ / 4 ≤ |⟪u, ψ⟫_ℝ| := by
  have hA : MeasurableSet {ξ : V | ‖ξ‖ < low} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hB : MeasurableSet {ξ : V | high < ‖ξ‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hcover : {ξ : V | low ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ high}ᶜ ⊆
      {ξ : V | ‖ξ‖ < low} ∪ {ξ : V | high < ‖ξ‖} := by
    intro ξ hξ
    simpa only [mem_compl_iff, mem_setOf_eq, mem_union, not_and_or, not_le] using hξ
  exact exists_fourierBand_union_charged_packet hA hB u φ hδ hφnorm
    (packetFourierBand_mono hcover hφ) hcharge

end NavierStokes
