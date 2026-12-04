import AffineBandMetricDrift
import AffineSobolevDriftWorkBound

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
/-- Metric-conjugated Schwartz transport remains continuous on the band;
    its energy work retains the bounded divergence contribution. -/
theorem exists_continuousOn_affineBand_metricSchwartzDrift_work
    {K : Set V} (hK : IsCompact K) {J : Set ℝ}
    (F : ℝ → Space ≃L[ℝ] Space)
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) J)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (hρ : ContinuousOn ρ J)
    {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbound : ∀ t ∈ J, ∀ i x, |ρ t i x| ≤ M)
    (hdiv : ∀ t ∈ J, ∀ x, |schwartzDriftDivergence (ρ t) x| ≤ D) :
    ∃ (B : Packet →L[ℝ] Packet) (T : ℝ → Packet →L[ℝ] Packet),
      (∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (B u)) ∧
      (∀ t u, T t u =
        affineMatrixLpLift (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap
          (physicalBesselSchwartzDrift 1 le_rfl (ρ t)
            (B (affineFramePacketMetric (F t) u)))) ∧
      ContinuousOn T J ∧
      ∀ t ∈ J, ∀ u ∈ packetFourierBand K,
        |⟪affineFramePacketMetric (F t) u,
          affineFramePacketMetric (F t) (T t u)⟫_ℝ| ≤
          (D / 2) * ‖affineFramePacketMetric (F t) u‖ ^ 2 := by
  obtain ⟨B, hrep, _hsch, _hskew, hcont⟩ := exists_compactBand_schwartzDriftOperator hK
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
    let A := affineFrameInverseTranspose (F t)
    change affineMatrixLpLift A.toContinuousLinearMap (affineMatrixLpLift A.symm.toContinuousLinearMap w) = w
    rw [← affineMatrixLpLift_comp_apply]
    have hA : A.toContinuousLinearMap.comp A.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ C³ := by
      apply ContinuousLinearMap.ext
      intro x
      exact A.apply_symm_apply x
    rw [hA]
    exact affinePointwiseOperatorFamily_id w
  refine ⟨B, T, hrep, ?_, hT, ?_⟩
  · intro t u
    rfl
  · intro t ht u hu
    have hband : G t u ∈ packetFourierBand K := by
      change (affineFrameInverseTranspose (F t)).toContinuousLinearMap.compLpL 2 vol u ∈ packetFourierBand K
      exact packetFourierBand_compLpL K _ hu
    change |⟪G t u, G t (Gi t (L t (G t u)))⟫_ℝ| ≤ (D / 2) * ‖G t u‖ ^ 2
    rw [hinv]
    exact abs_real_inner_physicalBesselSchwartzDrift_le (ρ t) hM hD
      (hbound t ht) (hdiv t ht) (hrep _ hband)

end NavierStokes
