import FourierPaddedWindowWork
import TerminalFourier

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- An interior charged packet gives a least earlier crossing of its
    pairing if the reset is below the chosen frontier. -/
theorem exists_earlier_packet_firstCrossing
    {a b frontier charge : ℝ} (hfrontier : frontier ≤ charge)
    (J : Set V) (U : ℝ → Packet) (hU : ContinuousOn U (Icc a b))
    (hreset : ∀ ψ ∈ packetFourierBand J, ‖ψ‖ = 1 → |⟪U a, ψ⟫_ℝ| < frontier)
    (hpacket : ∃ t ∈ Ioo a b, ∃ ψ : Packet, ‖ψ‖ = 1 ∧
      ψ ∈ packetFourierBand J ∧ charge ≤ |⟪U t, ψ⟫_ℝ|) :
    ∃ s ∈ Ioo a b, ∃ ψ : Packet, ‖ψ‖ = 1 ∧ ψ ∈ packetFourierBand J ∧
      |⟪U s, ψ⟫_ℝ| = frontier ∧ ∀ q ∈ Ico a s, |⟪U q, ψ⟫_ℝ| < frontier := by
  obtain ⟨t, ht, ψ, hψ, hψband, hψcharge⟩ := hpacket
  let f (q : ℝ) := |⟪U q, ψ⟫_ℝ|
  have hf : ContinuousOn f (Icc a t) :=
    ((hU.mono (Icc_subset_Icc_right ht.2.le)).inner continuousOn_const).abs
  obtain ⟨s, hs, hhit, hpre⟩ := exists_first_crossing ht.1.le hf
    (hreset ψ hψband hψ) (hfrontier.trans hψcharge)
  exact ⟨s, ⟨hs.1, hs.2.trans_lt ht.2⟩, ψ, hψ, hψband, hhit, hpre⟩

end NavierStokes
