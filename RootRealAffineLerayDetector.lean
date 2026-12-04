import RootAffineLerayRetainedDetector
import RootAffineLerayRealProjection

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev phaseVolume := (vol).prod vol

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The actual finite collar, affine Leray, and real readout preserve the
    detector pairing in the affine metric. -/
theorem re_inner_rootRealAffineLerayFiniteMask_eq_sum_maskMass
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (F : Space ≃L[ℝ] Space) (u : Packet) (physical : V → Space)
    (hreal : ∀ᵐ x ∂vol, u x = complexAffineVelocity (physical x))
    (hu : affinePhysicalLeray (affineFrameInverseTranspose F) u = u) :
    let D := affineFrameInverseTranspose F
    let L := D.toContinuousLinearMap.compLpL 2 vol
    let Q := finiteRootVelocity I p hp hb ψ hψ a ha hab u
    let W := affinePhysicalLeray D Q
    (⟪L (rootPacketRealProjection W), L u⟫_ℂ).re =
      ∑ j ∈ I, ∫ z, a j z * ‖rootVelocityPacketAnalysis (p j) (hp j) (hb j) (ψ j) (hψ j) (L u) z‖ ^ 2
        ∂phaseVolume := by
  intro D L Q W
  calc
    (⟪L (rootPacketRealProjection W), L u⟫_ℂ).re = (⟪L W, L u⟫_ℂ).re := by
      simpa only [L, D] using re_inner_affineMetric_rootPacketRealProjection_of_real_input F u W physical hreal
    _ = _ := by
      simpa only [W, Q, L] using re_inner_affineLeray_finiteRootVelocity_eq_sum_maskMass I p hp hb ψ hψ a ha hab D u hu

end NavierStokes
