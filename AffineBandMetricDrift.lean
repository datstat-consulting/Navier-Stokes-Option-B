import AffineBandSchwartzDrift
import AffineFrameAdjointDecay

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
local notation "vol" => (volume : Measure V)

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000 in
/-- The metric conjugate of divergence-free transport is a continuous
    bounded operator family with zero affine metric work on the band. -/
theorem exists_continuousOn_affineBand_metricSchwartzDrift
    {K : Set V} (hK : IsCompact K) {J : Set ℝ}
    (F : ℝ → Space ≃L[ℝ] Space)
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) J)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (hρ : ContinuousOn ρ J)
    (hdiv : ∀ t ∈ J, ∀ x, schwartzDriftDivergence (ρ t) x = 0) :
    ∃ (B : Packet →L[ℝ] Packet) (T : ℝ → Packet →L[ℝ] Packet),
      (∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (B u)) ∧
      (∀ (q : Fin 3 → 𝓢(V, ℝ)) (f : 𝓢(V, C³)), f.toLp 2 vol ∈ packetFourierBand K →
        (physicalBesselSchwartzDrift 1 le_rfl q).comp B (f.toLp 2 vol) =
          (schwartzDriftTransport q f).toLp 2 vol) ∧
      (∀ t u, T t u =
        affineMatrixLpLift (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap
          (physicalBesselSchwartzDrift 1 le_rfl (ρ t)
            (B (affineFramePacketMetric (F t) u)))) ∧
      ContinuousOn T J ∧
      ∀ t ∈ J, ∀ u ∈ packetFourierBand K,
        ⟪affineFramePacketMetric (F t) u,
          affineFramePacketMetric (F t) (T t u)⟫_ℝ = 0 := by
  obtain ⟨B, hrep, hsch, hskew, hcont⟩ := exists_compactBand_schwartzDriftOperator hK
  let G (t : ℝ) := affineFramePacketMetric (F t)
  let Gi (t : ℝ) := affineMatrixLpLift (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap
  let L (t : ℝ) := (physicalBesselSchwartzDrift 1 le_rfl (ρ t)).comp B
  let T (t : ℝ) := (Gi t).comp ((L t).comp (G t))
  have hG : ContinuousOn G J := by
    exact affineMatrixLpLift.continuous.comp_continuousOn
      (complexAffineOperator.continuous.comp_continuousOn
        (spatialTranspose.continuous.comp_continuousOn hFinv))
  have hGi : ContinuousOn Gi J := by
    change ContinuousOn (fun t => affineMatrixLpLift
      (complexAffineOperator (spatialTranspose (F t).toContinuousLinearMap))) J
    exact affineMatrixLpLift.continuous.comp_continuousOn
      (complexAffineOperator.continuous.comp_continuousOn
        (spatialTranspose.continuous.comp_continuousOn hF))
  have hL : ContinuousOn L J := hcont ρ hρ
  have hT : ContinuousOn T J := hGi.clm_comp (hL.clm_comp hG)
  have hinv (t : ℝ) (w : Packet) : G t (Gi t w) = w := by
    let D := affineFrameInverseTranspose (F t)
    change affineMatrixLpLift D.toContinuousLinearMap (affineMatrixLpLift D.symm.toContinuousLinearMap w) = w
    rw [← affineMatrixLpLift_comp_apply]
    have hD : D.toContinuousLinearMap.comp D.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ C³ := by
      apply ContinuousLinearMap.ext
      intro x
      exact D.apply_symm_apply x
    rw [hD]
    exact affinePointwiseOperatorFamily_id w
  refine ⟨B, T, hrep, hsch, ?_, hT, ?_⟩
  · intro t u
    rfl
  · intro t ht u hu
    have hband : G t u ∈ packetFourierBand K := by
      change (affineFrameInverseTranspose (F t)).toContinuousLinearMap.compLpL 2 vol u ∈ packetFourierBand K
      exact packetFourierBand_compLpL K _ hu
    change ⟪G t u, G t (Gi t (L t (G t u)))⟫_ℝ = 0
    rw [hinv]
    exact hskew (ρ t) (hdiv t ht) (G t u) hband

end NavierStokes
