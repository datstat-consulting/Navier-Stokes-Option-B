import AffineCoreInternalConvection
import AffineLerayTransport
import AffineDiffusionTimeResidual
import AffineProjectedAnnularEnergyTest

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 2400 in
/-- The material derivative is taken in the reference covector frame.
    Its exact cancellation for the conjugated Leray channel leaves the
    signed drift and metric diffusion commutators on the child chart. -/
theorem affineCoreMovingCommutator_eq_drift_sub_diffusion
    {σ ν : ℝ} (hσ : 1 ≤ σ) (P : Packet →L[ℝ] Packet)
    {A : ℝ → V ≃L[ℝ] V} {G : ℝ → C³ ≃L[ℂ] C³}
    (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hG : ∀ t ξ, G t (affineFrequencyCovector ξ) =
      affineFrequencyCovector ((A t).symm.toContinuousLinearMap.adjoint ξ))
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    {J : Set ℝ} {τ : ℝ} {u₀ : ℝ → Packet} {d z : Packet} (hu : HasDerivWithinAt u₀ d J τ)
    (hz : RepresentsFourierSobolev 1 (affinePacketCovectorPullback (A τ) (hdet τ) (G τ) (u₀ τ)) z) :
    let hs := zero_le_one.trans hσ
    let U (t : ℝ) := affinePacketCovectorPullback (A t) (hdet t) (G t)
    let Q (t : ℝ) := transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (G t) m ψ hψ
    let Q₀ := referenceProjectedShortTimeAntiWick m ψ hψ
    let Q₁ := transportedAffineProjectedPositiveBesselAntiWick (A τ) (hdet τ) (G τ) m ψ hψ 1 zero_le_one
    let Qn := movingProjectedNegativeBesselAntiWick ψ hψ σ hs (A τ) (hdet τ) (G τ) m
    let v := U τ (u₀ τ)
    let w := Q τ v
    let T := besselSchwartzDrift σ hσ ρ hM hB hρ hdiv
    let D := affineBesselMetricDiffusion σ hσ (A τ)
    let L (e x c : Packet) := negativeBesselSnapshot σ hs e + T x - ν • D c
    RepresentsFourierSobolev 1 w (Q₁ z) ∧
    HasDerivWithinAt (fun t => affinePacketCovectorPullback (A t).symm
      (affine_frame_det_symm_eq_one (A t) (hdet t)) (G t).symm (Q t (U t (u₀ t)))) (Q₀ d) J τ ∧
    P (L (U τ (Q₀ d)) w (Q₁ z) - Qn (L (U τ d) v z)) =
      P (transportedAffineBesselDriftCommutator σ hσ (A τ) (hdet τ) (G τ) m ψ hψ ρ hM hB hρ hdiv v -
        ν • transportedAffineProjectedBesselDiffusion σ hσ (A τ) (hdet τ) (G τ) m ψ hψ z) := by
  intro hs U Q Q₀ Q₁ Qn v w T D L
  refine ⟨hz.transportedAffineProjected zero_le_one (A τ) (hdet τ) (G τ) m ψ hψ,
    hasDerivWithinAt_transportedAffineProjectedShortTimeAntiWick_in_reference_frame
    hdet hG m ψ hψ hu, ?_⟩
  have hQn := movingProjectedNegativeBesselAntiWick_eq_transported ψ hψ σ hs (A τ) (hdet τ) (G τ) m
  change Qn = _ at hQn
  have hSnapshot (e : Packet) : Qn (negativeBesselSnapshot σ hs e) = negativeBesselSnapshot σ hs (Q τ e) := by
    rw [hQn]
    exact affineProjectedNegativeBesselAntiWick_snapshot (G τ) _ _ σ hs _ _ _ e
  have hCancel : Qn (negativeBesselSnapshot σ hs (U τ d)) = negativeBesselSnapshot σ hs (U τ (Q₀ d)) :=
    (hSnapshot _).trans (congrArg (negativeBesselSnapshot σ hs)
      (transportedAffineProjectedShortTimeAntiWick_covectorPullback (A τ) (hdet τ) (G τ)
        (hG τ) m ψ hψ d))
  have hT : transportedAffineBesselDriftCommutator σ hσ (A τ) (hdet τ) (G τ) m ψ hψ ρ hM hB hρ hdiv v =
      T w - Qn (T v) := by
    rw [hQn]
    rfl
  have hD : transportedAffineProjectedBesselDiffusion σ hσ (A τ) (hdet τ) (G τ) m ψ hψ z =
      D (Q₁ z) - Qn (D z) := by
    unfold transportedAffineProjectedBesselDiffusion
    rw [affineProjectedBesselDiffusion_eq_commutator hσ, hQn]
    rfl
  apply congrArg P
  rw [hT, hD]
  dsimp only [L]
  rw [map_sub Qn, map_add Qn, map_smul Qn, hCancel, smul_sub]
  abel

end NavierStokes
