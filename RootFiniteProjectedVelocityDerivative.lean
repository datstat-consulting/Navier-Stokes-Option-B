import AffineLerayTimeDerivative
import RootFiniteVelocityActivation
import RootPacketRealProjection

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

/-- Projection in the moving frame contributes the metric derivative
    and the projected derivative of the input packet. -/
theorem hasDerivWithinAt_rootRealAffineProjected
    {J : Set ℝ} {τ : ℝ} {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivWithinAt (fun t => (F t).toContinuousLinearMap) F' J τ)
    {W : ℝ → Packet} {W' : Packet} (hW : HasDerivWithinAt W W' J τ) :
    let D := affineFrameInverseTranspose (F τ)
    let M' := affineFrameLerayMetricDerivative (F τ) F'
    HasDerivWithinAt (fun t => rootPacketRealProjection (affinePhysicalLeray (affineFrameInverseTranspose (F t)) (W t)))
      (rootPacketRealProjection (affinePhysicalLerayMetricDerivative D M' (W τ) + affinePhysicalLeray D W')) J τ := by
  exact rootPacketRealProjection.hasFDerivAt.comp_hasDerivWithinAt τ
    ((hasDerivWithinAt_affineFramePhysicalLeray hF).clm_apply hW)

set_option maxHeartbeats 650000 in
/-- The real projected finite-mask velocity differentiates into the moving
    metric correction, the input derivative and the signed mask activation. -/
noncomputable def hasDerivWithinAt_rootRealAffineProjected_finiteRootVelocity {ι : Type*}
    (S : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {J : Set ℝ} {τ K : ℝ} (hK : 0 < K) (a : ℝ → ι → V × V → ℝ) (ha : ∀ t j, Measurable (a t j))
    (ha₁ : ∀ t j z, |a t j z| ≤ 1) (d : ι → V × V → ℝ) (hd : ∀ j, Measurable (d j))
    (hD : ∀ j z, |d j z| ≤ K)
    (hTaylor : ∀ j ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      ∀ z, |a t j z - a τ j z - (t - τ) * d j z| ≤ ε * |t - τ|)
    {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivWithinAt (fun t => (F t).toContinuousLinearMap) F' J τ)
    {u : ℝ → Packet} {u' : Packet} (hu : HasDerivAt u u' τ) :=
  let hW := hasDerivAt_finiteRootVelocity_of_activation S p hp hb ψ hψ hK a ha ha₁ d hd hD hTaylor hu
  hasDerivWithinAt_rootRealAffineProjected (J := J) (τ := τ) (F := F) (F' := F') hF hW.hasDerivWithinAt

#print axioms hasDerivWithinAt_rootRealAffineProjected
#print axioms hasDerivWithinAt_rootRealAffineProjected_finiteRootVelocity

end NavierStokes
