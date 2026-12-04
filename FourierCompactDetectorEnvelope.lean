import FourierAnnularDetectorDensity
import FourierPaddedDetectorPacket
import CompactFinitePacketProjection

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- One compact padded Fourier band uniformly approximates a compact
    family of detectors. Its approximants are contractive and the band excludes zero. -/
theorem exists_compact_paddedBand_approximants
    (A : Set Packet) (hA : IsCompact A) (K : Set V) (hK : IsCompact K)
    (hKzero : (0 : V) ∉ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Set V, IsCompact J ∧ K ⊆ J ∧ (0 : V) ∉ J ∧
      ∀ d ∈ A, ∃ d₀ : Packet, d₀ ∈ packetFourierBand J ∧
        ‖d₀‖ ≤ ‖d‖ ∧ ‖d - d₀‖ < ε := by
  classical
  obtain ⟨centers, hcenters, happrox⟩ :=
    exists_finite_packet_projection_of_compact A compactAnnularFourierPackets hA
      (fun d _ => compactAnnularFourierPackets_dense d) hε
  choose S hS hSzero hSmem using fun z : centers => hcenters z z.property
  let J := K ∪ ⋃ z : centers, S z
  have hJ : IsCompact J := hK.union (isCompact_iUnion fun z => hS z)
  let W := Submodule.span ℝ (↑centers : Set Packet)
  letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
  have hW : W ≤ packetFourierBand J := by
    apply Submodule.span_le.mpr
    intro z hz
    let z' : centers := ⟨z, Finset.mem_coe.mp hz⟩
    apply packetFourierBand_mono (show S z' ⊆ J from ?_) (hSmem z')
    intro ξ hξ
    exact Or.inr (mem_iUnion.mpr ⟨z', hξ⟩)
  have hJzero : (0 : V) ∉ J := by
    rintro (hk | hS')
    · exact hKzero hk
    · obtain ⟨z, hz⟩ := mem_iUnion.mp hS'
      exact hSzero z hz
  refine ⟨J, hJ, subset_union_left, hJzero, ?_⟩
  intro d hd
  refine ⟨W.starProjection d, hW (W.starProjection_apply_mem d), W.norm_starProjection_apply_le d, ?_⟩
  exact happrox d hd

end NavierStokes
