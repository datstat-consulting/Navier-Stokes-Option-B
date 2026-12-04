import RootBandedAffineDivergence
import RootChannelMaskBand
import AffineLerayAdjointRange

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 800000 in
/-- The compact-band real velocity of the actual projected finite mask
    has solenoidal affine sharp. The same field can serve as the
    advecting velocity in the strip energy equation. -/
theorem spatialDivergence_rootBandRealVelocity_affineLeray_finiteMask
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hoff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0)
    (a : ℝ → ι → V × V → ℝ) (ha : ∀ t j, Measurable (a t j)) (hab : ∀ t j z, |a t j z| ≤ 1)
    (frame : ℝ → Space ≃L[ℝ] Space) (u : ℝ → Packet) (J : Set ℝ) :
    let Q (t : ℝ) := finiteRootVelocity I p hp hb ψ hψ (a t) (ha t) (hab t) (u t)
    let W (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (frame t)) (Q t)
    let w := rootBandRealVelocity K hK W
    let v : Velocity := fun z => affineSharp (frame z.2) (w z)
    (∀ t ∈ J, ∀ x, spatialDivergence (fun y => affineSharp (frame t) (w (y, t))) x = 0) ∧
      (∀ t ∈ J, ∀ x, spatialDivergence (fun y => v (y, t)) x = 0) := by
  intro Q W w v
  have hDiv (t : ℝ) (x : Space) :
      spatialDivergence (fun y => affineSharp (frame t) (w (y, t))) x = 0 := by
    have hQ : Q t ∈ packetFourierBand K :=
      finiteRootVelocity_mem_packetFourierBand I p hp hb ψ hψ (a t) (ha t) (hab t) hoff (u t)
    have hW : W t ∈ packetFourierBand K := by
      dsimp only [W]
      exact affinePhysicalLeray_mem_packetFourierBand (affineFrameInverseTranspose (frame t)) K hQ
    have hFixed : affinePhysicalLeray (affineFrameInverseTranspose (frame t)) (W t) = W t := by
      dsimp only [W]
      exact affinePhysicalLeray_idempotent (affineFrameInverseTranspose (frame t)) (Q t)
    simpa only [w, rootBandRealVelocity] using
      @spatialDivergence_affineSharp_rootBandRealEvaluation_eq_zero (frame t) K hK (W t) hW hFixed x
  refine ⟨fun t _ x => hDiv t x, ?_⟩
  intro t _ x
  simpa only [v] using hDiv t x

end NavierStokes
