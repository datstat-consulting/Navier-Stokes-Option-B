import VectorBesselAntiWick
import EndpointLocalizedOrComplement

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Signal" => SignalL2 V
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)

private theorem inner_vector_eq_sum (u v : Packet) :
    ⟪u, v⟫_ℂ = ∑ i : Fin 3, ⟪vectorL2Coordinates vol u i, vectorL2Coordinates vol v i⟫_ℂ := by
  rw [← (vectorL2Coordinates vol).inner_map_map u v, PiLp.inner_apply]

theorem vectorShortTimeAntiWick_component (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (a : V × V → ℝ)
    (ha : Measurable a) (hb : ∀ p, |a p| ≤ 1) (u : Packet) (i : Fin 3) :
    vectorL2Coordinates vol (vectorShortTimeAntiWick ψ hψ a ha hb u) i =
      shortTimeAntiWick ψ hψ a ha hb (vectorL2Coordinates vol u i) := by
  change (vectorL2Coordinates vol ((vectorL2Coordinates vol).symm
    (WithLp.toLp 2 (fun j => shortTimeAntiWick ψ hψ a ha hb (vectorL2Coordinates vol u j))))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem vectorShortTimeAntiWick_inner_symm (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (a : V × V → ℝ)
    (ha : Measurable a) (hb : ∀ p, |a p| ≤ 1) (u v : Packet) :
    ⟪vectorShortTimeAntiWick ψ hψ a ha hb u, v⟫_ℂ =
      ⟪u, vectorShortTimeAntiWick ψ hψ a ha hb v⟫_ℂ := by
  simp only [inner_vector_eq_sum, vectorShortTimeAntiWick_component]
  apply Finset.sum_congr rfl
  intro i _
  let Q := shortTimeAntiWick ψ hψ a ha hb
  have hQ : Q.adjoint = Q := antiWick_adjoint_eq (shortTimeFourierIsometry ψ hψ) ha hb
  have h := ContinuousLinearMap.adjoint_inner_left Q (vectorL2Coordinates vol v i)
    (vectorL2Coordinates vol u i)
  rwa [hQ] at h

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- Componentwise short-time anti-Wick localization is self-adjoint
    for the real velocity pairing. -/
theorem vectorShortTimeAntiWick_realAdjoint (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (a : V × V → ℝ)
    (ha : Measurable a) (hb : ∀ p, |a p| ≤ 1) :
    (vectorShortTimeAntiWick ψ hψ a ha hb).adjoint = vectorShortTimeAntiWick ψ hψ a ha hb := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  change (⟪vectorShortTimeAntiWick ψ hψ a ha hb u, v⟫_ℂ).re =
    (⟪u, vectorShortTimeAntiWick ψ hψ a ha hb v⟫_ℂ).re
  exact congrArg Complex.re (vectorShortTimeAntiWick_inner_symm ψ hψ a ha hb u v)

/-- A charged velocity packet gives a charged vector anti-Wick pairing
    or a quantitative norm in the complementary velocity field. -/
theorem charged_endpoint_vectorAntiWick_or_complement (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (a : V × V → ℝ)
    (ha : Measurable a) (hb : ∀ p, |a p| ≤ 1) (u φ : Packet) {δ : ℝ}
    (hφ : ‖φ‖ ≤ 1) (hcharge : δ ≤ |⟪u, φ⟫_ℝ|) :
    ‖vectorShortTimeAntiWick ψ hψ a ha hb φ‖ ≤ 1 ∧
      (δ / 2 ≤ |⟪u, vectorShortTimeAntiWick ψ hψ a ha hb φ⟫_ℝ| ∨
        δ / 2 ≤ ‖u - vectorShortTimeAntiWick ψ hψ a ha hb u‖) := by
  exact charged_endpoint_localized_or_complement (vectorShortTimeAntiWick ψ hψ a ha hb)
    (vectorShortTimeAntiWick_realAdjoint ψ hψ a ha hb)
    (norm_vectorShortTimeAntiWick_le_one ψ hψ a ha hb) u φ hφ hcharge

end NavierStokes
