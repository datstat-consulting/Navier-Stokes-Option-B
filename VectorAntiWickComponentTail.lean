import VectorAntiWickEndpointSplit
import AntiWickMaskDefectTail

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable def phaseVolume : Measure (V × V) := (volume : Measure V).prod (volume : Measure V)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The complementary vector anti-Wick norm is bounded by the sum of the
    three componentwise short-time Fourier tails outside the mask plateau. -/
theorem norm_vectorAntiWick_complement_sq_le_componentTails
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (a : V × V → ℝ) (ha : Measurable a) (hb : ∀ p, |a p| ≤ 1)
    (hpos : ∀ p, 0 ≤ a p) (core : Set (V × V)) (hcore : MeasurableSet core)
    (hplateau : ∀ p ∈ core, a p = 1) (u : Packet) :
    ‖u - vectorShortTimeAntiWick ψ hψ a ha hb u‖ ^ 2 ≤
      ∑ i : Fin 3, ∫ z in coreᶜ,
        ‖shortTimeFourierIsometry ψ hψ (vectorL2Coordinates vol u i) z‖ ^ 2 ∂phaseVolume := by
  let Q := vectorShortTimeAntiWick ψ hψ a ha hb
  let w := affinePacketVectorEquiv.symm (u - Q u)
  have hnorm : ‖u - Q u‖ = Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
    rw [← norm_affinePacketVectorEquiv, affinePacketVectorEquiv.apply_symm_apply]
  have hsumNonneg : 0 ≤ ∑ i : Fin 3, ‖w i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnormsq := congrArg (fun x : ℝ => x ^ 2) hnorm
  change ‖u - Q u‖ ^ 2 = (Real.sqrt (∑ i : Fin 3, ‖w i‖ ^ 2)) ^ 2 at hnormsq
  rw [Real.sq_sqrt hsumNonneg] at hnormsq
  have hw (i : Fin 3) : w i = vectorL2Coordinates vol u i -
      shortTimeAntiWick ψ hψ a ha hb (vectorL2Coordinates vol u i) := by
    change vectorL2Coordinates vol (u - Q u) i = _
    rw [map_sub]
    simp only [PiLp.sub_apply, Q, vectorShortTimeAntiWick_component]
  rw [hnormsq]
  apply Finset.sum_le_sum
  intro i hi
  rw [hw i]
  have hdefect := norm_sq_antiWick_sub_apply_le (shortTimeFourierIsometry ψ hψ)
    ha (b := fun _ => 1) measurable_const hb (fun _ => by norm_num) (vectorL2Coordinates vol u i)
  rw [antiWick_one] at hdefect
  have htail := antiWick_maskDefect_le_phaseTail (shortTimeFourierIsometry ψ hψ)
    ha hb hpos core hcore hplateau (vectorL2Coordinates vol u i)
  exact hdefect.trans htail

/-- A charged vector endpoint packet detects the collar or forces a
    quantitative short-time Fourier tail in one velocity component. -/
theorem charged_endpoint_vectorAntiWick_or_componentTail
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (a : V × V → ℝ) (ha : Measurable a) (hb : ∀ p, |a p| ≤ 1)
    (hpos : ∀ p, 0 ≤ a p) (core : Set (V × V)) (hcore : MeasurableSet core)
    (hplateau : ∀ p ∈ core, a p = 1) (u φ : Packet) {δ : ℝ}
    (hδ : 0 ≤ δ) (hφ : ‖φ‖ ≤ 1) (hcharge : δ ≤ |⟪u, φ⟫_ℝ|) :
    (∃ ψpacket : Packet, ψpacket = vectorShortTimeAntiWick ψ hψ a ha hb φ ∧ ‖ψpacket‖ ≤ 1 ∧
      δ / 2 ≤ |⟪u, ψpacket⟫_ℝ|) ∨
    ∃ i : Fin 3, ((δ / 2) ^ 2) / 3 ≤ ∫ z in coreᶜ,
      ‖shortTimeFourierIsometry ψ hψ (vectorL2Coordinates vol u i) z‖ ^ 2 ∂phaseVolume := by
  obtain ⟨hφQ, hlocal | hcomp⟩ := charged_endpoint_vectorAntiWick_or_complement ψ hψ a ha hb u φ hφ hcharge
  · exact Or.inl ⟨_, rfl, hφQ, hlocal⟩
  · right
    have hsquare : (δ / 2) ^ 2 ≤ ‖u - vectorShortTimeAntiWick ψ hψ a ha hb u‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcomp 2
    have hsum := hsquare.trans (norm_vectorAntiWick_complement_sq_le_componentTails
      ψ hψ a ha hb hpos core hcore hplateau u)
    by_contra h
    push Not at h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp only [Fin.sum_univ_three] at hsum
    linarith

end NavierStokes
