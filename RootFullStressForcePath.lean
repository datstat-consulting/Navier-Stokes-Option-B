import RootProjectedStressForce
import RootAffineStressPressureCoordinate
import FourierUnionChargedPacket

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol

/-- Reconstruct the full projected divergence of a compact-band stress.
    One bounded inverse Bessel map works on the entire time strip. -/
theorem exists_continuous_rootFullStressForce
    {L : Set V} (hL : IsCompact L) {J : Set ℝ} {s : ℝ} (hs : 1 ≤ s)
    (F : ℝ → Space ≃L[ℝ] Space) (S : ℝ → Stress)
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) J)
    (hInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J)
    (hS : ContinuousOn S J)
    (hBand : ∀ t ∈ J, ∀ᵐ ξ ∂vol, ξ ∉ L → (𝓕 (S t) : Stress) ξ = 0) :
    ∃ B : ℝ → Packet, ContinuousOn B J ∧ ∀ t ∈ J, B t ∈ packetFourierBand L ∧
      negativeBesselSnapshot s (zero_le_one.trans hs) (B t) =
        affineBesselStressDivergence (affineFrameInverseTranspose (F t)) s hs (S t) := by
  let C (t : ℝ) := affineBesselStressDivergence (affineFrameInverseTranspose (F t)) s hs (S t)
  have hC : ContinuousOn C J := fun t ht =>
    tendsto_affineBesselStressDivergence_of_real_frame_and_stress hs (hF t ht) (hInv t ht) (hS t ht)
  obtain ⟨B, hB⟩ := exists_root_bandedForce_realization hL s (zero_le_one.trans hs)
  refine ⟨B ∘ C, B.continuous.comp_continuousOn hC, fun t ht => hB (C t) ?_⟩
  filter_upwards [ae_affineBesselStressDivergence_eq_weighted_symbol
    (affineFrameInverseTranspose (F t)) hs (S t), hBand t ht] with ξ hξ hSξ hOutside
  change affineBesselStressDivergence (affineFrameInverseTranspose (F t)) s hs (S t) ξ = 0
  rw [hξ, hSξ hOutside, rootStressDivergenceSymbol]
  simp [map_zero]

/-- The signed weak momentum coordinate has a continuous physical force
    on the strip. The linear terms and the full stress band determine its
    support, including the part of the stress outside the velocity band. -/
theorem exists_continuous_rootSignedMomentumForce
    {K L : Set V} (hL : IsCompact L) {J : Set ℝ} {s : ℝ} (hs : 1 ≤ s)
    (F : ℝ → Space ≃L[ℝ] Space) (S : ℝ → Stress) (du linear : ℝ → Packet)
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) J)
    (hInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J)
    (hS : ContinuousOn S J)
    (hBand : ∀ t ∈ J, ∀ᵐ ξ ∂vol, ξ ∉ L → (𝓕 (S t) : Stress) ξ = 0)
    (hdu : ContinuousOn du J) (hLinear : ContinuousOn linear J)
    (hLinearBand : ∀ t ∈ J, du t ∈ packetFourierBand K ∧ linear t ∈ packetFourierBand K) :
    let neg := negativeBesselSnapshot s (zero_le_one.trans hs)
    ∃ R : ℝ → Packet, ContinuousOn R J ∧ ∀ t ∈ J, R t ∈ packetFourierBand (K ∪ L) ∧
      neg (R t) = neg (du t) - neg (linear t) +
        affineBesselStressDivergence (affineFrameInverseTranspose (F t)) s hs (S t) := by
  intro neg
  obtain ⟨B, hB, hBcoord⟩ := exists_continuous_rootFullStressForce hL hs F S hF hInv hS hBand
  refine ⟨fun t => du t - linear t + B t, (hdu.sub hLinear).add hB, ?_⟩
  intro t ht
  obtain ⟨hD, hL₀⟩ := hLinearBand t ht
  obtain ⟨hB₀, hCoord⟩ := hBcoord t ht
  constructor
  · exact (packetFourierBand (K ∪ L)).add_mem
      (packetFourierBand_mono subset_union_left ((packetFourierBand K).sub_mem hD hL₀))
      (packetFourierBand_mono subset_union_right hB₀)
  · let Q := @negativeBesselSnapshotCLM (EuclideanSpace ℂ (Fin 3)) _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ _) s (zero_le_one.trans hs)
    change Q (du t - linear t + B t) = Q (du t) - Q (linear t) + _
    rw [map_add, map_sub, show Q (B t) = _ from hCoord]

end NavierStokes
