import AffineBandlimitedRegularity
import RootAffineLerayRealProjection
import RootChannelMaskBand
import RootRealMaskTimeMomentum
import RootSelfConvectionStressContinuity

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

attribute [local irreducible] affinePhysicalLeray affineFrameInverseTranspose rootPacketRealProjection
  finiteRootVelocity rootBandRealVelocity rootBandRealEvaluation

set_option maxHeartbeats 130000 in
private theorem realAffineProjected_band_properties {K : Set V} (hK : IsCompact K)
    (hSym : ∀ ξ ∈ K, -ξ ∈ K) (F : Space ≃L[ℝ] Space) {u : Packet} (hu : u ∈ packetFourierBand K) :
    let P := affinePhysicalLeray (affineFrameInverseTranspose F)
    let z := rootPacketRealProjection (P u)
    z ∈ packetFourierBand K ∧ rootPacketRealProjection z = z ∧ P z = z := by
  intro P z
  have hP : P u ∈ packetFourierBand K :=
    affinePhysicalLeray_mem_packetFourierBand (affineFrameInverseTranspose F) K hu
  have hReal : rootPacketRealProjection (rootPacketRealProjection (P u)) = rootPacketRealProjection (P u) :=
    rootPacketRealProjection_eq_self_of_real_input (rootPacketRealProjection (P u))
      (fun x : V => complexPacketRealVelocity ((P u) x)) (coeFn_rootPacketRealProjection (P u))
  have hComm : P z = rootPacketRealProjection (P (P u)) :=
    @affinePhysicalLeray_commutes_rootPacketRealProjection_of_band F K hK (P u) hP
  have hIdem : P (P u) = P u := affinePhysicalLeray_idempotent (affineFrameInverseTranspose F) u
  have hBand : rootPacketRealProjection (P u) ∈ packetFourierBand K :=
    @rootPacketRealProjection_mem_packetFourierBand K hK hSym (P u) hP
  have hProjected : P z = z :=
    hComm.trans (congrArg (fun v : Packet => rootPacketRealProjection v) hIdem)
  exact ⟨hBand, hReal, hProjected⟩

set_option maxHeartbeats 130000 in
private theorem ae_eq_rootBandRealEvaluation_of_realPacket {K : Set V} (hK : IsCompact K)
    {u : Packet} (hu : u ∈ packetFourierBand K) (hReal : rootPacketRealProjection u = u) :
    ∀ᵐ x ∂vol, u x = complexAffineVelocity (rootBandRealEvaluation K hK (chart x) u) := by
  have hRead := @ae_rootPacketRealProjection_eq_rootBandRealEvaluation K hK u hu
  filter_upwards [hRead] with x hx
  exact (congrArg (fun g : Packet => g x) hReal.symm).trans hx

set_option maxHeartbeats 130000 in
/-- One order-two Sobolev coordinate map works on every slice of the real
    affine-Leray finite mask and its compact-band real representative. -/
theorem exists_orderTwo_realAffineProjected_finiteRootVelocity
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hSym : ∀ ξ ∈ K, -ξ ∈ K)
    (hOff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0)
    (a : ℝ → ι → V × V → ℝ) (ha : ∀ t j, Measurable (a t j)) (ha₁ : ∀ t j z, |a t j z| ≤ 1)
    (F : ℝ → Space ≃L[ℝ] Space) (u : ℝ → Packet) :
    let U (t : ℝ) := finiteRootVelocity I p hp hb ψ hψ (a t) (ha t) (ha₁ t) (u t)
    let P (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let W (t : ℝ) := rootPacketRealProjection (P t (U t))
    let w := rootBandRealVelocity K hK W
    ∃ Q : Packet →L[ℝ] Packet,
      (∀ z ∈ packetFourierBand K, RepresentsFourierSobolev 2 z (Q z)) ∧
      (∀ t, W t ∈ packetFourierBand K ∧ rootPacketRealProjection (W t) = W t ∧ P t (W t) = W t) ∧
      ∀ t, ∀ᵐ x ∂vol, W t x = complexAffineVelocity (w (chart x, t)) := by
  intro U P W w
  obtain ⟨_, _, Q, _, hQ⟩ := exists_packetFourierBand_sobolevOperator hK 2
  have hRaw (t : ℝ) : U t ∈ packetFourierBand K :=
    finiteRootVelocity_mem_packetFourierBand I p hp hb ψ hψ (a t) (ha t) (ha₁ t) hOff (u t)
  have hSlice (t : ℝ) : W t ∈ packetFourierBand K ∧
      rootPacketRealProjection (W t) = W t ∧ P t (W t) = W t :=
    realAffineProjected_band_properties hK hSym (F t) (hRaw t)
  refine ⟨Q, hQ, hSlice, ?_⟩
  intro t
  change ∀ᵐ x ∂vol, W t x = complexAffineVelocity (rootBandRealVelocity K hK W (chart x, t))
  unfold rootBandRealVelocity
  exact ae_eq_rootBandRealEvaluation_of_realPacket hK (hSlice t).1 (hSlice t).2.1

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A continuous compact-band packet path supplies its own spatial
    square-integrable stress on the same strip. -/
theorem exists_continuous_rootSelfConvectionStress_of_band
    {K : Set V} (hK : IsCompact K) {J : Set ℝ} {W : ℝ → Packet} (hW : ContinuousOn W J)
    (hBand : ∀ t ∈ J, W t ∈ packetFourierBand K)
    {M : ℝ → C³ →L[ℂ] C³} (hM : ContinuousOn M J) :
    ∃ S : ℝ → Stress, ContinuousOn S J ∧
      ∀ t ∈ J, (velocityPressureStressL1 (W t) ((M t).compLpL 2 vol (W t)) : V → ComplexPressureStress)
        =ᵐ[vol] (S t : V → ComplexPressureStress) := by
  classical
  obtain ⟨E₃, _, h₃⟩ := exists_continuous_packetFourierBand_toLpThree hK
  obtain ⟨_, _, E₆, _, h₆, _⟩ := exists_packetFourierBand_toLpSix hK
  let S (t : ℝ) : Stress :=
    if ht : t ∈ J then
      rootVelocityStressL2 (E₃ ⟨W t, hBand t ht⟩) ((M t).compLpL 6 vol (E₆ ⟨W t, hBand t ht⟩))
    else 0
  have hRep (t : ℝ) (ht : t ∈ J) :
      (velocityPressureStressL1 (W t) ((M t).compLpL 2 vol (W t)) : V → ComplexPressureStress)
        =ᵐ[vol] (S t : V → ComplexPressureStress) := by
    dsimp only [S]
    rw [dif_pos ht]
    let z : packetFourierBand K := ⟨W t, hBand t ht⟩
    exact ae_velocityPressureStressL1_eq_rootVelocityStressL2 (M t) (W t) (E₃ z) (E₆ z)
      (h₃ z).symm (h₆ z).symm
  exact ⟨S, continuousOn_rootSelfConvectionStress_of_same_slices hK hW hBand hM hRep, hRep⟩

#print axioms exists_orderTwo_realAffineProjected_finiteRootVelocity
#print axioms exists_continuous_rootSelfConvectionStress_of_band

end NavierStokes
