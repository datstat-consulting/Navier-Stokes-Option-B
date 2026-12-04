import PeriodicRecordedAffineWeightedAnnularCoreCommutator

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

noncomputable local instance detectorPacketRealInnerProduct : InnerProductSpace ℝ Packet :=
  InnerProductSpace.complexToReal
noncomputable local instance detectorPacketRealInner : Inner ℝ Packet := detectorPacketRealInnerProduct.toInner

/-- The first residual is a linear map on the order-one coordinate, which
    recovers the physical packet in the drift term. -/
noncomputable def affineFirstResidualDetector {σ : ℝ} (hσ : 1 ≤ σ) (ν : ℝ)
    (P : Packet →L[ℝ] Packet)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (D : C³ ≃L[ℂ] C³) (n : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B) :
    Packet →L[ℝ] Packet :=
  let recov := @physicalFourierSobolevCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 1 zero_le_one
  let drift := transportedAffineBesselDriftCommutator σ hσ A hdet D n ψ hψ ρ hM hB hρ hdiv
  let diffusion := transportedAffineProjectedBesselDiffusion σ hσ A hdet D n ψ hψ
  P.comp (drift.comp recov - ν • diffusion)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 950000 in
/-- Testing the actual first residual gives the adjoint detector paired with
    the same order-one coordinate as the material core equation. -/
theorem affineFirstResidual_pairing_eq_detectorAdjoint {σ : ℝ} (hσ : 1 ≤ σ) (ν : ℝ)
    (P : Packet →L[ℝ] Packet)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (D : C³ ≃L[ℂ] C³) (n : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    {u z₁ : Packet} (hz₁ : RepresentsFourierSobolev 1 u z₁) (φ : Packet) :
    let E := affineFirstResidualDetector hσ ν P A hdet D n ψ hψ ρ hM hB hρ hdiv
    ⟪P (transportedAffineBesselDriftCommutator σ hσ A hdet D n ψ hψ ρ hM hB hρ hdiv u -
        ν • transportedAffineProjectedBesselDiffusion σ hσ A hdet D n ψ hψ z₁), φ⟫_ℝ =
      ⟪z₁, E.adjoint φ⟫_ℝ := by
  intro E
  let drift := transportedAffineBesselDriftCommutator σ hσ A hdet D n ψ hψ ρ hM hB hρ hdiv
  let diffusion := transportedAffineProjectedBesselDiffusion σ hσ A hdet D n ψ hψ
  have hPhysical : u = physicalFourierSobolev 1 zero_le_one z₁ := hz₁.eq_physical zero_le_one
  have hApply : E z₁ = P (drift (physicalFourierSobolev 1 zero_le_one z₁) - ν • diffusion z₁) := rfl
  have hResidual : P (drift u - ν • diffusion z₁) = E z₁ :=
    (congrArg (fun v : Packet => P (drift v - ν • diffusion z₁)) hPhysical).trans hApply.symm
  exact (congrArg (fun v : Packet => ⟪v, φ⟫_ℝ) hResidual).trans
    (ContinuousLinearMap.adjoint_inner_right E z₁ φ).symm

#print axioms affineFirstResidual_pairing_eq_detectorAdjoint

end NavierStokes
