import PeriodicAffineCutoffDiffusionBridge
import PeriodicAffineComplexMovingWeak

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem dot_smul_right (c : ℝ) (v w : Space) :
    dotVelocity v (c • w) = c * dotVelocity v w := by
  simp [dotVelocity, Finset.mul_sum, mul_left_comm]

set_option maxHeartbeats 7000000 in
/-- The diffusion in the localized physical one-form equation pairs
    with a complex adjoint test through its order-two Fourier coordinate. -/
theorem periodicAffine_complexDiffusion_pairing
    (ν : ℝ) (e : Space ≃L[ℝ] Space) (w : Space → Space) (hw : ContDiff ℝ ∞ w)
    (f : 𝓢(V, C³)) (hf : ∀ y, f y = complexAffineVelocity (w (chart y)))
    (z v : Packet) (hz : RepresentsFourierSobolev 2 (f.toLp 2 vol) z)
    (Ψ : V → C³) (hΨ : ∀ᵐ y ∂vol, v y = Ψ y) :
    let diffusion (y : V) := affineDiffusion e (fun q => w q.1) (chart y, 0)
    let packet := affinePhysicalMetricDiffusion (affineEuclideanFrame e) z
    Integrable (fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (ν • diffusion y)) ∧
      (∫ y, dotVelocity (complexPacketRealVelocity (Ψ y)) (ν • diffusion y)) =
        ⟪ν • packet, v⟫_ℝ := by
  intro diffusion packet
  have hD : ∀ᵐ y ∂vol, packet y = complexAffineVelocity (diffusion y) :=
    affinePhysicalMetricDiffusion_eq_chart_affineDiffusion e w hw f hf hz
  have hi : Integrable (fun y : V => (⟪packet y, v y⟫_ℂ).re) :=
    Complex.reCLM.integrable_comp (L2.integrable_inner packet v)
  have hae : (fun y : V => (⟪packet y, v y⟫_ℂ).re) =ᵐ[vol]
      fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (diffusion y) := by
    filter_upwards [hD, hΨ] with y hDy hvy
    rw [hDy, hvy, re_inner_complexAffineVelocity_left]
    rfl
  have hphysical : Integrable (fun y => dotVelocity (complexPacketRealVelocity (Ψ y)) (diffusion y)) :=
    hi.congr hae
  have hpair : (∫ y, dotVelocity (complexPacketRealVelocity (Ψ y)) (diffusion y)) =
      ⟪packet, v⟫_ℝ := by
    change (∫ y, dotVelocity (complexPacketRealVelocity (Ψ y)) (diffusion y)) = (⟪packet, v⟫_ℂ).re
    rw [L2.inner_def]
    calc
      _ = ∫ y, (⟪packet y, v y⟫_ℂ).re := integral_congr_ae hae.symm
      _ = _ := integral_re (𝕜 := ℂ) (L2.integrable_inner packet v)
  constructor
  · simpa only [dot_smul_right] using hphysical.const_mul ν
  · calc
      _ = ν * (∫ y, dotVelocity (complexPacketRealVelocity (Ψ y)) (diffusion y)) := by
        simp only [dot_smul_right, integral_const_mul]
      _ = ν * ⟪packet, v⟫_ℝ := congrArg (ν * ·) hpair
      _ = _ := (real_inner_smul_left packet v ν).symm

end NavierStokes
