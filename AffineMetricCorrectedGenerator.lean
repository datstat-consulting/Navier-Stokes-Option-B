import AffineMetricCorrectedGap
import AffineLerayTimeContinuity
import AffineBandSchwartzDrift
import AffineMovingBandDiffusion
import AffineSolenoidalGalerkinSections
import AffineBandDiffusionCancellation

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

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
set_option maxRecDepth 4096
set_option maxHeartbeats 9000000 in
/-- A continuous annular generator with the affine Leray adjoint has the
    physical stretch and drift, preserves the solenoidal band, and has
    the dual metric gap. -/
theorem exists_affineMetric_corrected_generator
    {K : Set V} (hK : IsCompact K) {J : Set ℝ} {r E ν κ M Ddiv : ℝ}
    (A : ℝ → V ≃L[ℝ] V)
    (hAinv : ContinuousOn (fun t => (A t).symm.toContinuousLinearMap) J)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) J)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J)
    (hF' : ContinuousOn F' J)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (hρ : ContinuousOn ρ J)
    (hM : 0 ≤ M) (hDdiv : 0 ≤ Ddiv)
    (hbound : ∀ t ∈ J, ∀ i x, |ρ t i x| ≤ M)
    (hdiv : ∀ t ∈ J, ∀ x, |schwartzDriftDivergence (ρ t) x| ≤ Ddiv)
    (hr : 0 ≤ r) (hE : 0 < E) (hν : 0 ≤ ν)
    (hframe : ∀ t ∈ J, ‖(A t).toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : (κ + Ddiv / 2) * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2)) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    ∃ (B D : ℝ → Packet →L[ℝ] Packet) (C : Packet →L[ℝ] Packet),
      (∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u)) ∧
      (∀ t ∈ J, ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) ∧
      (∀ t u, (B t).adjoint u = D t u + P (L
        ((affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
          ((affineCompactBandDrift hK C (ρ t)).adjoint (L (P u)) -
            (affineFramePacketStretch (F t) (F' t)).adjoint (L (P u)))))) ∧
      ContinuousOn B J ∧
      (∀ t ∈ J, ∀ u ∈ annularEuclideanSolenoidalBand K,
        (B t).adjoint u ∈ annularEuclideanSolenoidalBand K) ∧
      ∀ t ∈ J, ∀ u ∈ annularEuclideanSolenoidalBand K,
        κ * ‖affineFramePacketDualMetric (F t) u‖ ^ 2 ≤
          ⟪affineFramePacketDualMetric (F t) u,
            affineFramePacketDualMetric (F t) ((B t).adjoint u +
              (affineFramePacketStretch (F t) (F' t)).adjoint u)⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L
  obtain ⟨D, hD, hsymbol⟩ := exists_continuousOn_affineBandDiffusion hK ν A hAinv
  obtain ⟨C, hC, _hsch, _hskew, hcont⟩ := exists_compactBand_schwartzDriftOperator hK
  let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
  let S (t : ℝ) := affineFramePacketStretch (F t) (F' t)
  let Q (t : ℝ) := (physicalBesselSchwartzDrift 1 le_rfl (ρ t)).comp C
  let T (t : ℝ) := affineCompactBandDrift hK C (ρ t)
  have hG : ContinuousOn G J := continuousOn_affineFramePhysicalLeray F hF hFinv
  have hS : ContinuousOn S J := by
    exact affineMatrixLpLift.continuous.comp_continuousOn
      (complexAffineOperator.continuous.comp_continuousOn
        ((spatialTranspose.continuous.comp_continuousOn hF').clm_comp
          (spatialTranspose.continuous.comp_continuousOn hFinv)))
  have hQ : ContinuousOn Q J := hcont ρ hρ
  have hT : ContinuousOn T J := by
    change ContinuousOn (fun t => P.comp ((Q t).comp P)) J
    exact continuousOn_const.clm_comp (hQ.clm_comp continuousOn_const)
  let W (t : ℝ) : Packet →L[ℝ] Packet := (T t).adjoint - (S t).adjoint
  let U (t : ℝ) : Packet →L[ℝ] Packet := P.comp (L.comp ((G t).adjoint.comp ((W t).comp (L.comp P))))
  let H (t : ℝ) : Packet →L[ℝ] Packet := D t + U t
  let B (t : ℝ) : Packet →L[ℝ] Packet := (H t).adjoint
  have hW : ContinuousOn W J := (continuousOn_realAdjoint T hT).sub (continuousOn_realAdjoint S hS)
  have hU : ContinuousOn U J := continuousOn_const.clm_comp
    (continuousOn_const.clm_comp ((continuousOn_realAdjoint G hG).clm_comp
      (hW.clm_comp continuousOn_const)))
  have hH : ContinuousOn H J := hD.add hU
  have hB : ContinuousOn B J := continuousOn_realAdjoint H hH
  have hBadj (t : ℝ) : (B t).adjoint = H t := by
    simp only [B, ContinuousLinearMap.adjoint_adjoint]
  have hformula (t : ℝ) (u : Packet) : (B t).adjoint u = D t u + P (L
      ((G t).adjoint ((T t).adjoint (L (P u)) - (S t).adjoint (L (P u))))) := by
    rw [hBadj]
    rfl
  have hDband (t : ℝ) (ht : t ∈ J) (u : Packet) (hu : u ∈ packetFourierBand K) :
      D t u ∈ packetFourierBand K := by
    have hu' := hu
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 u : Packet) ξ = 0 at hu'
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (D t u) : Packet) ξ = 0
    filter_upwards [hsymbol t ht u hu, hu'] with ξ hξ huξ hnot
    rw [hξ, huξ hnot, smul_zero]
  have hPL (x : Packet) : L (P (L x)) = P (L x) := by
    have h := affineEuclideanLeray_commutes_bandProjection hK.isClosed.measurableSet (L x)
    change P (L (L x)) = L (P (L x)) at h
    rw [affinePhysicalLeray_idempotent] at h
    exact h.symm
  have hWband (t : ℝ) (ht : t ∈ J) (u : Packet) (hu : u ∈ annularEuclideanSolenoidalBand K) :
      (B t).adjoint u ∈ annularEuclideanSolenoidalBand K := by
    have hu' := mem_annularEuclideanSolenoidalBand.mp hu
    apply mem_annularEuclideanSolenoidalBand.mpr
    have hDu := hDband t ht u hu'.1
    have hDuL : L (D t u) = D t u := by
      rw [affineBandDiffusion_commutes_leray (A t) ν (D t) (hsymbol t ht)
        (ContinuousLinearEquiv.refl ℂ C³) u hu'.1, hu'.2]
    rw [hformula]
    constructor
    · exact (packetFourierBand K).add_mem hDu ((packetFourierBand K).starProjection_apply_mem _)
    · rw [map_add, hDuL, hPL]
  have hgap (t : ℝ) (ht : t ∈ J) (u : Packet) (hu : u ∈ annularEuclideanSolenoidalBand K) :
      κ * ‖affineFramePacketDualMetric (F t) u‖ ^ 2 ≤
        ⟪affineFramePacketDualMetric (F t) u,
          affineFramePacketDualMetric (F t) ((B t).adjoint u + (S t).adjoint u)⟫_ℝ := by
    have hu' := mem_annularEuclideanSolenoidalBand.mp hu
    have hPu : P u = u := (Submodule.starProjection_eq_self_iff).2 hu'.1
    have hf : (B t).adjoint u = D t u + P (L ((G t).adjoint ((T t).adjoint u - (S t).adjoint u))) := by
      rw [hformula, hPu, hu'.2]
    exact affineMetricProjected_dual_gap hK (A t) (F t) (B t) (D t) (S t) C hC
      (ρ t) hM hDdiv (hbound t ht) (hdiv t ht) hr hE hν (hframe t ht) hbandRadius hbudget
        (hsymbol t ht) u hu'.1 hu'.2 hf
  exact ⟨B, D, C, hC, hsymbol, hformula, hB, hWband, hgap⟩

end NavierStokes
