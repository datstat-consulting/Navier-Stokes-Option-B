import AffineDualDriftWork
import AffineDualDiffusionGenerator
import AffineBandSchwartzDrift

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
set_option maxHeartbeats 9000000 in
/-- Diffusion, the physical backward stretch, compressed transport, and a
    bounded-work remainder form a stopped generator in the dual metric. -/
theorem exists_affineBand_dualStopped_generator
    {K : Set V} (hK : IsCompact K) {J : Set ℝ} {r E ν κ loss M Ddiv : ℝ}
    (A : ℝ → V ≃L[ℝ] V)
    (hAinv : ContinuousOn (fun t => (A t).symm.toContinuousLinearMap) J)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J)
    (hF' : ContinuousOn F' J)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (hρ : ContinuousOn ρ J)
    (hM : 0 ≤ M) (hDdiv : 0 ≤ Ddiv)
    (hbound : ∀ t ∈ J, ∀ i x, |ρ t i x| ≤ M)
    (hdiv : ∀ t ∈ J, ∀ x, |schwartzDriftDivergence (ρ t) x| ≤ Ddiv)
    (R : ℝ → Packet →L[ℝ] Packet) (hR : ContinuousOn R J)
    (hRwork : ∀ t ∈ J, ∀ u ∈ packetFourierBand K,
      -(loss * ‖affineFramePacketDualMetric (F t) u‖ ^ 2) ≤
        ⟪affineFramePacketDualMetric (F t) u, affineFramePacketDualMetric (F t) (R t u)⟫_ℝ)
    (hr : 0 ≤ r) (hE : 0 < E) (hν : 0 ≤ ν)
    (hframe : ∀ t ∈ J, ‖(A t).toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : (κ + loss + Ddiv / 2) * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2)) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∃ (B D : ℝ → Packet →L[ℝ] Packet) (C : Packet →L[ℝ] Packet),
      (∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u)) ∧
      (∀ t ∈ J, ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) ∧
      (∀ t u, (B t).adjoint u = D t u - (affineFramePacketStretch (F t) (F' t)).adjoint u +
        (affineCompactBandDrift hK C (ρ t)).adjoint u + P (R t (P u))) ∧
      ContinuousOn B J ∧
      (∀ t ∈ J, ∀ u ∈ packetFourierBand K, (B t).adjoint u ∈ packetFourierBand K) ∧
      ∀ t ∈ J, ∀ u ∈ packetFourierBand K,
        κ * ‖affineFramePacketDualMetric (F t) u‖ ^ 2 ≤
          ⟪affineFramePacketDualMetric (F t) u,
            affineFramePacketDualMetric (F t) ((B t).adjoint u +
              (affineFramePacketStretch (F t) (F' t)).adjoint u)⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  obtain ⟨B₀, D, hsymbol, hB₀formula, hB₀, hB₀band, hB₀gap⟩ :=
    exists_affineBand_dualDiffusionStretch_generator (κ := κ + loss + Ddiv / 2)
      hK A hAinv F F' hFinv hF' hr hE hν hframe hbandRadius hbudget
  obtain ⟨C, hC, _hsch, _hskew, hcont⟩ := exists_compactBand_schwartzDriftOperator hK
  let L (t : ℝ) := (physicalBesselSchwartzDrift 1 le_rfl (ρ t)).comp C
  let T (t : ℝ) := affineCompactBandDrift hK C (ρ t)
  let Rc (t : ℝ) : Packet →L[ℝ] Packet := P.comp ((R t).comp P)
  have hL : ContinuousOn L J := hcont ρ hρ
  have hT : ContinuousOn T J := by
    change ContinuousOn (fun t => P.comp ((L t).comp P)) J
    exact continuousOn_const.clm_comp (hL.clm_comp continuousOn_const)
  have hRc : ContinuousOn Rc J := continuousOn_const.clm_comp (hR.clm_comp continuousOn_const)
  let Rca (t : ℝ) : Packet →L[ℝ] Packet := (Rc t).adjoint
  let U (t : ℝ) : Packet →L[ℝ] Packet := B₀ t + T t
  let B (t : ℝ) : Packet →L[ℝ] Packet := U t + Rca t
  have hB : ContinuousOn B J := (hB₀.add hT).add (continuousOn_realAdjoint Rc hRc)
  have hsum (X Y : Packet →L[ℝ] Packet) : (X + Y).adjoint = X.adjoint + Y.adjoint :=
    map_add (ContinuousLinearMap.adjointAux (𝕜 := ℝ) (E := Packet) (F := Packet)) X Y
  have hBadj (t : ℝ) (u : Packet) : (B t).adjoint u = (B₀ t).adjoint u + (T t).adjoint u + Rc t u := by
    have hBsum : (B t).adjoint = (U t).adjoint + (Rca t).adjoint := hsum (U t) (Rca t)
    have hUsum : (U t).adjoint = (B₀ t).adjoint + (T t).adjoint := hsum (B₀ t) (T t)
    have hRca : (Rca t).adjoint = Rc t := ContinuousLinearMap.adjoint_adjoint (Rc t)
    rw [hBsum, hUsum, hRca]
    rfl
  have hPadj : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hPfix (u : Packet) (hu : u ∈ packetFourierBand K) : P u = u :=
    (Submodule.starProjection_eq_self_iff).2 hu
  have hHband (t : ℝ) (u : Packet) (hu : u ∈ packetFourierBand K) :
      affineFramePacketDualMetric (F t) u ∈ packetFourierBand K := by
    let Q := (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap.adjoint
    have hQ : affineFramePacketDualMetric (F t) = affineMatrixLpLift Q :=
      affinePointwiseOperator_adjoint (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap
    rw [hQ]
    exact packetFourierBand_compLpL K Q hu
  have hHP (t : ℝ) (u : Packet) :
      affineFramePacketDualMetric (F t) (P u) = P (affineFramePacketDualMetric (F t) u) := by
    let Q := (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap.adjoint
    have hQ : affineFramePacketDualMetric (F t) = affineMatrixLpLift Q :=
      affinePointwiseOperator_adjoint (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap
    rw [hQ]
    exact (packetFourierBand_projection_commutes hK.isClosed.measurableSet Q u).symm
  have hRcwork (t : ℝ) (u : Packet) (hu : u ∈ packetFourierBand K) :
      ⟪affineFramePacketDualMetric (F t) u, affineFramePacketDualMetric (F t) (Rc t u)⟫_ℝ =
        ⟪affineFramePacketDualMetric (F t) u, affineFramePacketDualMetric (F t) (R t u)⟫_ℝ := by
    let H := affineFramePacketDualMetric (F t)
    change ⟪H u, H (P (R t (P u)))⟫_ℝ = ⟪H u, H (R t u)⟫_ℝ
    rw [hPfix u hu, hHP]
    have h := ContinuousLinearMap.adjoint_inner_right P (H u) (H (R t u))
    rw [hPadj, hPfix (H u) (hHband t u hu)] at h
    exact h
  have hTband (t : ℝ) (ht : t ∈ J) (u : Packet) : (T t).adjoint u ∈ packetFourierBand K := by
    have htformula := affineCompactBandDrift_adjoint_apply hK C hC (ρ t) hM hDdiv
      (hbound t ht) (hdiv t ht) u
    change (T t).adjoint u = _ at htformula
    rw [htformula]
    exact (packetFourierBand K).sub_mem
      ((packetFourierBand K).neg_mem ((packetFourierBand K).starProjection_apply_mem _))
      ((packetFourierBand K).starProjection_apply_mem _)
  refine ⟨B, D, C, hC, hsymbol, ?_, hB, ?_, ?_⟩
  · intro t u
    rw [hBadj, hB₀formula]
    rfl
  · intro t ht u hu
    rw [hBadj]
    exact (packetFourierBand K).add_mem
      ((packetFourierBand K).add_mem (hB₀band t ht u hu) (hTband t ht u))
      ((packetFourierBand K).starProjection_apply_mem _)
  · intro t ht u hu
    let H := affineFramePacketDualMetric (F t)
    let S := (affineFramePacketStretch (F t) (F' t)).adjoint
    have hbase := hB₀gap t ht u hu
    have hTwork := affineCompactBandDrift_dualMetric_work hK C hC (ρ t) hM hDdiv
      (hbound t ht) (hdiv t ht) (F t) u hu
    have hRbound := hRwork t ht u hu
    have hRwork' := hRcwork t u hu
    have heq : H ((B t).adjoint u + S u) =
        H ((B₀ t).adjoint u + S u) + H ((T t).adjoint u) + H (Rc t u) := by
      rw [hBadj]
      simp only [map_add]
      abel
    change κ * ‖H u‖ ^ 2 ≤ ⟪H u, H ((B t).adjoint u + S u)⟫_ℝ
    rw [heq, inner_add_right, inner_add_right, hRwork']
    have hTlower := (abs_le.mp hTwork).1
    change (κ + loss + Ddiv / 2) * ‖H u‖ ^ 2 ≤ ⟪H u, H ((B₀ t).adjoint u + S u)⟫_ℝ at hbase
    nlinarith only [hbase, hTlower, hRbound]

end NavierStokes
