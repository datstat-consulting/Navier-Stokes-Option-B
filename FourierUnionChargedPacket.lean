import FourierMeasurableBandComplement
import HilbertFixedChargedNormingPacket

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

/-- A Fourier-band inclusion induces the corresponding packet-subspace inclusion. -/
theorem packetFourierBand_mono {A B : Set V} (hAB : A ⊆ B) :
    packetFourierBand A ≤ packetFourierBand B := by
  intro φ hφ
  change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ A → (𝓕 φ : Packet) ξ = 0 at hφ
  change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ B → (𝓕 φ : Packet) ξ = 0
  filter_upwards [hφ] with ξ hξ hout
  exact hξ (fun hin => hout (hAB hin))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- A charged packet supported in a union of two measurable Fourier sets
    gives a unit charged packet in one of the two sets. -/
theorem exists_fourierBand_union_charged_packet
    {A B : Set V} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (u φ : Packet) {δ : ℝ} (hδ : 0 < δ) (hφnorm : ‖φ‖ = 1)
    (hφ : φ ∈ packetFourierBand (A ∪ B)) (hcharge : δ ≤ |⟪u, φ⟫_ℝ|) :
    ∃ ψ : Packet, ‖ψ‖ = 1 ∧ (ψ ∈ packetFourierBand A ∨ ψ ∈ packetFourierBand B) ∧
      δ / 4 ≤ |⟪u, ψ⟫_ℝ| := by
  letI : CompleteSpace (packetFourierBand A) := (isClosed_packetFourierBand hA).completeSpace_coe
  letI : CompleteSpace (packetFourierBand B) := (isClosed_packetFourierBand hB).completeSpace_coe
  let P := (packetFourierBand A).starProjection
  let v := P φ
  let w := φ - v
  have hv : v ∈ packetFourierBand A := (packetFourierBand A).starProjection_apply_mem φ
  have hvnorm : ‖v‖ ≤ 1 := ((packetFourierBand A).norm_starProjection_apply_le φ).trans_eq hφnorm
  have hwnorm : ‖w‖ ≤ 2 := by
    exact (norm_sub_le φ v).trans (by linarith)
  have hwhole : w ∈ packetFourierBand (A ∪ B) :=
    (packetFourierBand (A ∪ B)).sub_mem hφ (packetFourierBand_mono (subset_union_left : A ⊆ A ∪ B) hv)
  have hcompl : w ∈ packetFourierBand Aᶜ := packetFourierBand_projection_complement_support_measurable hA φ
  have hw : w ∈ packetFourierBand B := by
    change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ A ∪ B → (𝓕 w : Packet) ξ = 0 at hwhole
    change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ Aᶜ → (𝓕 w : Packet) ξ = 0 at hcompl
    change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ B → (𝓕 w : Packet) ξ = 0
    filter_upwards [hwhole, hcompl] with ξ hwholeξ hcomplξ hout
    by_cases hξ : ξ ∈ A
    · exact hcomplξ (by simpa only [mem_compl_iff, not_not] using hξ)
    · exact hwholeξ (by simp only [mem_union, not_or]; exact ⟨hξ, hout⟩)
  have hpair : ⟪u, φ⟫_ℝ = ⟪u, v⟫_ℝ + ⟪u, w⟫_ℝ := by
    rw [← inner_add_right]
    congr 1
    dsimp only [v, w]
    abel
  have hsplit : δ / 2 ≤ |⟪u, v⟫_ℝ| ∨ δ / 2 ≤ |⟪u, w⟫_ℝ| := by
    have htri := abs_add_le ⟪u, v⟫_ℝ ⟪u, w⟫_ℝ
    rw [hpair] at hcharge
    by_contra h
    push Not at h
    linarith
  have hδ' : 0 < δ / 2 := by positivity
  rcases hsplit with hvcharge | hwcharge
  · have hvfixed : (packetFourierBand A).starProjection v = v :=
      (Submodule.starProjection_eq_self_iff).2 hv
    obtain ⟨ψ, hψ, hψfixed, hψcharge⟩ := exists_fixed_unit_packet_of_charged_pairing
      hδ' (by norm_num : (0 : ℝ) < 2) (packetFourierBand A).starProjection u v
      hvfixed (by linarith) hvcharge
    refine ⟨ψ, hψ, Or.inl ((Submodule.starProjection_eq_self_iff).1 hψfixed), ?_⟩
    convert hψcharge using 1 <;> ring
  · have hwfixed : (packetFourierBand B).starProjection w = w :=
      (Submodule.starProjection_eq_self_iff).2 hw
    obtain ⟨ψ, hψ, hψfixed, hψcharge⟩ := exists_fixed_unit_packet_of_charged_pairing
      hδ' (by norm_num : (0 : ℝ) < 2) (packetFourierBand B).starProjection u w
      hwfixed hwnorm hwcharge
    refine ⟨ψ, hψ, Or.inr ((Submodule.starProjection_eq_self_iff).1 hψfixed), ?_⟩
    convert hψcharge using 1 <;> ring

end NavierStokes
