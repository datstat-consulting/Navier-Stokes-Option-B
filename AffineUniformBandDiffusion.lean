import AffineMovingBandDiffusion
import AffineBandDiffusionUpper
import AffineBandlimitedHilbert

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- Moving-band diffusion can be chosen with an operator norm controlled
    uniformly by the inverse frame and the outer band radius. -/
theorem exists_uniformlyBounded_affineBandDiffusion
    {K : Set V} (hK : IsCompact K) {J : Set ℝ} {ν E R : ℝ}
    (hν : 0 ≤ ν) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (A : ℝ → V ≃L[ℝ] V)
    (hAinv : ContinuousOn (fun t => (A t).symm.toContinuousLinearMap) J)
    (hframe : ∀ t ∈ J, ‖(A t).symm.toContinuousLinearMap‖ ≤ E)
    (hband : ∀ ξ ∈ K, ‖ξ‖ ≤ R) :
    ∃ D : ℝ → Packet →L[ℝ] Packet, ContinuousOn D J ∧
      (∀ t ∈ J, ‖D t‖ ≤ ν * (2 * Real.pi) ^ 2 * (E * R) ^ 2) ∧
      ∀ t ∈ J, ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  obtain ⟨D, hDc, hsymbol⟩ := exists_continuousOn_affineBandDiffusion hK ν A hAinv
  let D' (t : ℝ) := (D t).comp P
  refine ⟨D', hDc.clm_comp continuousOn_const, ?_, ?_⟩
  · intro t ht
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖D t (P x)‖ ≤ (ν * (2 * Real.pi) ^ 2 * (E * R) ^ 2) * ‖x‖
    exact (norm_affineBandDiffusion_le (A t) hν hE hR (hframe t ht) hband (D t)
      (hsymbol t ht) (P x) ((packetFourierBand K).starProjection_apply_mem x)).trans
        (mul_le_mul_of_nonneg_left ((packetFourierBand K).norm_starProjection_apply_le x) (by positivity))
  · intro t ht u hu
    change ∀ᵐ ξ ∂vol, (𝓕 (D t (P u)) : Packet) ξ = _
    rw [(Submodule.starProjection_eq_self_iff).2 hu]
    exact hsymbol t ht u hu

end NavierStokes
