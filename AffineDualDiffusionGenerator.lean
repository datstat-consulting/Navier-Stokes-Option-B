import AffineDualDiffusionGap
import AffineMovingBandDiffusion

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

private theorem continuousOn_realAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {J : Set ℝ}
    (Z : ℝ → H →L[ℝ] H) (hZ : ContinuousOn Z J) :
    ContinuousOn (fun t => (Z t).adjoint) J :=
  ContinuousLinearMap.adjoint.continuous.comp_continuousOn hZ

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 6000000 in
/-- The actual opposite-adjoint affine stretch and positive annular
    diffusion form a band-preserving generator with the dual metric gap. -/
theorem exists_affineBand_dualDiffusionStretch_generator
    {K : Set V} (hK : IsCompact K) {J : Set ℝ} {r E ν κ : ℝ}
    (A : ℝ → V ≃L[ℝ] V)
    (hAinv : ContinuousOn (fun t => (A t).symm.toContinuousLinearMap) J)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J)
    (hF' : ContinuousOn F' J)
    (hr : 0 ≤ r) (hE : 0 < E) (hν : 0 ≤ ν)
    (hframe : ∀ t ∈ J, ‖(A t).toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : κ * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2)) :
    ∃ (B D : ℝ → Packet →L[ℝ] Packet),
      (∀ t ∈ J, ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) ∧
      (∀ t u, (B t).adjoint u = D t u - (affineFramePacketStretch (F t) (F' t)).adjoint u) ∧
      ContinuousOn B J ∧
      (∀ t ∈ J, ∀ x ∈ packetFourierBand K, (B t).adjoint x ∈ packetFourierBand K) ∧
      ∀ t ∈ J, ∀ x ∈ packetFourierBand K,
        κ * ‖affineFramePacketDualMetric (F t) x‖ ^ 2 ≤
          ⟪affineFramePacketDualMetric (F t) x,
            affineFramePacketDualMetric (F t) ((B t).adjoint x +
              (affineFramePacketStretch (F t) (F' t)).adjoint x)⟫_ℝ := by
  obtain ⟨D, hD, hsymbol⟩ := exists_continuousOn_affineBandDiffusion hK ν A hAinv
  let S (t : ℝ) := affineFramePacketStretch (F t) (F' t)
  have hS : ContinuousOn S J := by
    exact affineMatrixLpLift.continuous.comp_continuousOn
      (complexAffineOperator.continuous.comp_continuousOn
        ((spatialTranspose.continuous.comp_continuousOn hF').clm_comp
          (spatialTranspose.continuous.comp_continuousOn hFinv)))
  let Sstar (t : ℝ) : Packet →L[ℝ] Packet := (S t).adjoint
  let H (t : ℝ) : Packet →L[ℝ] Packet := D t - Sstar t
  let B (t : ℝ) : Packet →L[ℝ] Packet := (H t).adjoint
  have hSstar : ContinuousOn Sstar J := continuousOn_realAdjoint S hS
  have hH : ContinuousOn H J := hD.sub hSstar
  have hB : ContinuousOn B J := continuousOn_realAdjoint H hH
  have hBadj (t : ℝ) : (B t).adjoint = H t := by
    simp only [B, ContinuousLinearMap.adjoint_adjoint]
  have hDband (t : ℝ) (ht : t ∈ J) (x : Packet) (hx : x ∈ packetFourierBand K) :
      D t x ∈ packetFourierBand K := by
    have hx' := hx
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 x : Packet) ξ = 0 at hx'
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (D t x) : Packet) ξ = 0
    filter_upwards [hsymbol t ht x hx, hx'] with ξ hξ hxξ hnot
    rw [hξ, hxξ hnot, smul_zero]
  have hSband (t : ℝ) (x : Packet) (hx : x ∈ packetFourierBand K) :
      (S t).adjoint x ∈ packetFourierBand K := by
    let M := complexAffineOperator ((spatialTranspose (F' t)).comp
      (spatialTranspose (F t).symm.toContinuousLinearMap))
    have hSadj : (S t).adjoint = affineMatrixLpLift M.adjoint := affinePointwiseOperator_adjoint M
    rw [hSadj]
    change M.adjoint.compLpL 2 vol x ∈ packetFourierBand K
    exact packetFourierBand_compLpL K _ hx
  refine ⟨B, D, hsymbol, ?_, hB, ?_, ?_⟩
  · intro t u
    rw [hBadj]
    rfl
  · intro t ht x hx
    rw [hBadj]
    change D t x - (S t).adjoint x ∈ packetFourierBand K
    exact (packetFourierBand K).sub_mem (hDband t ht x hx) (hSband t x hx)
  · intro t ht x hx
    have hdiff := affineFrame_dualMetric_diffusion_gap (A t) hr hE (hframe t ht) hν hbandRadius hbudget
      (F t) x (D t x) hx (hsymbol t ht x hx)
    have heq : (B t).adjoint x + (affineFramePacketStretch (F t) (F' t)).adjoint x = D t x := by
      rw [hBadj]
      change (D t x - (S t).adjoint x) + (S t).adjoint x = D t x
      exact sub_add_cancel _ _
    rw [heq]
    exact hdiff

end NavierStokes
