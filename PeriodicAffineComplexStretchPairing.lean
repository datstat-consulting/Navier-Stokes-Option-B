import PeriodicAffineStretchBridge
import PeriodicAffineComplexMovingWeak

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 5000000 in
/-- The affine strain term in the physical cutoff equation pairs with a
    complex test through the frame-stretch operator on the L² packet. -/
theorem periodicAffine_complexStretch_pairing
    (a : ℝ) (e : Space ≃L[ℝ] Space) (A : Space →L[ℝ] Space)
    (U v : Packet) (Vcut : V → Space) (Ψ : V → C³)
    (hU : ∀ᵐ y ∂vol, U y = complexAffineVelocity (Vcut y))
    (hΨ : ∀ᵐ y ∂vol, v y = Ψ y) :
    let F' := a⁻¹ ^ 2 • A.comp e.toContinuousLinearMap
    let S := spatialTranspose (a⁻¹ ^ 2 • (e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)))
    Integrable (fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (S (Vcut y))) ∧
      (∫ y, dotVelocity (complexPacketRealVelocity (Ψ y)) (S (Vcut y))) =
        ⟪affineFramePacketStretch e F' U, v⟫_ℝ := by
  intro F' S
  let w := affineFramePacketStretch e F' U
  have hw : ∀ᵐ y ∂vol, w y = complexAffineVelocity (S (Vcut y)) :=
    ae_affineFramePacketStretch_eq_periodicLowStrain a e A U Vcut hU
  have hi : Integrable (fun y : V => (⟪w y, v y⟫_ℂ).re) :=
    Complex.reCLM.integrable_comp (L2.integrable_inner w v)
  have hae : (fun y : V => (⟪w y, v y⟫_ℂ).re) =ᵐ[vol]
      fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (S (Vcut y)) := by
    filter_upwards [hw, hΨ] with y hwy hvy
    rw [hwy, hvy, re_inner_complexAffineVelocity_left]
    rfl
  refine ⟨hi.congr hae, ?_⟩
  change (∫ y, dotVelocity (complexPacketRealVelocity (Ψ y)) (S (Vcut y))) = (⟪w, v⟫_ℂ).re
  rw [L2.inner_def]
  calc
    _ = ∫ y, (⟪w y, v y⟫_ℂ).re := integral_congr_ae hae.symm
    _ = _ := integral_re (𝕜 := ℂ) (L2.integrable_inner w v)

end NavierStokes
