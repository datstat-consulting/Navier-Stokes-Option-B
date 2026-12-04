import RootPacketRealProjection
import RootBandRealVelocityRegularity
import RootChannelLinearIncrementBand
import RootChannelMaskBand
import RootFiniteVelocityActivation

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

theorem ae_rootPacketRealProjection_eq_rootBandRealEvaluation
    {K : Set V} (hK : IsCompact K) {u : Packet} (hu : u ∈ packetFourierBand K) :
    ∀ᵐ x ∂vol, rootPacketRealProjection u x =
      complexAffineVelocity (rootBandRealEvaluation K hK (chart x) u) := by
  filter_upwards [coeFn_rootPacketRealProjection u, ae_rootBandRealEvaluation hK hu] with x hx hreal
  exact hx.trans (congrArg complexAffineVelocity hreal)

/-- A banded packet derivative represents the actual physical time
    derivative on the strip, including the real projection of complex masks. -/
theorem ae_rootPacketRealProjection_eq_rootBandRealVelocity_derivWithin
    {K : Set V} (hK : IsCompact K) {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    {W : ℝ → Packet} {dW : Packet} (hW : ∀ r ∈ Icc a b, W r ∈ packetFourierBand K)
    (hd : HasDerivWithinAt W dW (Icc a b) t) :
    ∀ᵐ x ∂vol, rootPacketRealProjection dW x = complexAffineVelocity
      (derivWithin (fun r => rootBandRealVelocity K hK W (chart x, r)) (Icc a b) t) := by
  have hBand := hasDerivWithinAt_mem_packetFourierBand hK.isClosed.measurableSet hab ht hW hd
  filter_upwards [ae_rootPacketRealProjection_eq_rootBandRealEvaluation hK hBand] with x hx
  have hderiv := (HasDerivWithinAt.rootBandRealVelocity_timeSlice hK hd (chart x)).derivWithin
    (uniqueDiffOn_Icc hab t ht)
  rw [hderiv]
  exact hx

/-- The time derivative of the masked velocity is the real part of the
    masked input derivative plus the signed activation. Both packets use
    the same Fourier band and canonical physical representative. -/
theorem ae_finiteRootVelocity_real_timeDerivative
    {ι : Type*} (S : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hoff : ∀ j ∈ S, ∀ ξ ∉ K, p j ξ = 0)
    {a b t k : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (hk : 0 < k)
    (mask : ℝ → ι → V × V → ℝ) (hm : ∀ t j, Measurable (mask t j))
    (hm₁ : ∀ t j z, |mask t j z| ≤ 1)
    (d : ι → V × V → ℝ) (hd : ∀ j, Measurable (d j)) (hdCap : ∀ j z, |d j z| ≤ k)
    (hTaylor : ∀ j ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝 t,
      ∀ z, |mask r j z - mask t j z - (r - t) * d j z| ≤ ε * |r - t|)
    {u : ℝ → Packet} {u' : Packet} (hu : HasDerivAt u u' t) :
    let Q (r : ℝ) (v : Packet) := finiteRootVelocity S p hp hb ψ hψ (mask r) (hm r) (hm₁ r) v
    let W (r : ℝ) := Q r (u r)
    let w := rootBandRealVelocity K hK W
    let D := Q t u' + finiteRootVelocityActivation S p hp hb ψ hψ d hd hk hdCap (u t)
    (∀ᵐ x ∂vol, rootPacketRealProjection (W t) x = complexAffineVelocity (w (chart x, t))) ∧
    (∀ᵐ x ∂vol, rootPacketRealProjection D x =
      complexAffineVelocity (derivWithin (fun r => w (chart x, r)) (Icc a b) t)) := by
  intro Q W w D
  have hBand (r : ℝ) : W r ∈ packetFourierBand K :=
    finiteRootVelocity_mem_packetFourierBand S p hp hb ψ hψ (mask r) (hm r) (hm₁ r) hoff (u r)
  have hDeriv : HasDerivAt W D t :=
    hasDerivAt_finiteRootVelocity_of_activation S p hp hb ψ hψ hk mask hm hm₁ d hd hdCap hTaylor hu
  exact ⟨ae_rootPacketRealProjection_eq_rootBandRealEvaluation hK (hBand t),
    ae_rootPacketRealProjection_eq_rootBandRealVelocity_derivWithin hK hab ht
      (fun r _ => hBand r) hDeriv.hasDerivWithinAt⟩

end NavierStokes
