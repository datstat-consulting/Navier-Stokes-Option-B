import AffineBandMetricDriftWork
import AffineMovingDiffusionGenerator
import AffineAnnularOperatorCompression

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem continuousOn_realAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {J : Set ℝ}
    (Z : ℝ → H →L[ℝ] H) (hZ : ContinuousOn Z J) :
    ContinuousOn (fun t => (Z t).adjoint) J :=
  ContinuousLinearMap.adjoint.continuous.comp_continuousOn hZ

private theorem padded_zero_adjoint_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P A : H →L[ℝ] H)
    (hP : P.adjoint = P) (u : H) :
    (hilbertPaddedGalerkinOperator P A 0).adjoint u = P (A.adjoint (P u)) := by
  rw [hilbertPaddedGalerkinOperator_adjoint_apply P A 0 hP u, zero_smul, add_zero]

private theorem realAdjoint_add_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A B C : H →L[ℝ] H) (u : H) :
    (A + (B + C).adjoint).adjoint u = A.adjoint u + B u + C u := by
  simp only [map_add, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.add_apply]
  abel

set_option maxHeartbeats 6000000 in
/-- Affine diffusion, metric transport with bounded divergence, and a controlled
    lower-order remainder give a band-preserving generator with the
    stopped metric gap. -/
theorem exists_stopped_affineBand_generator_with_drift_work
    {K : Set V} (hK : IsCompact K) {a b r E ν κ loss M Ddiv : ℝ}
    (A : ℝ → V ≃L[ℝ] V)
    (hAinv : ContinuousOn (fun t => (A t).symm.toContinuousLinearMap) (Icc a b))
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b))
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b))
    (hF' : ContinuousOn F' (Icc a b))
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (hρ : ContinuousOn ρ (Icc a b))
    (hM : 0 ≤ M) (hDdiv : 0 ≤ Ddiv)
    (hbound : ∀ t ∈ Icc a b, ∀ i x, |ρ t i x| ≤ M)
    (hdiv : ∀ t ∈ Icc a b, ∀ x, |schwartzDriftDivergence (ρ t) x| ≤ Ddiv)
    (R : ℝ → Packet →L[ℝ] Packet) (hR : ContinuousOn R (Icc a b))
    (hRwork : ∀ t ∈ Icc a b, ∀ u ∈ packetFourierBand K,
      -(loss * ‖affineFramePacketMetric (F t) u‖ ^ 2) ≤
        ⟪affineFramePacketMetric (F t) u, affineFramePacketMetric (F t) (R t u)⟫_ℝ)
    (hr : 0 ≤ r) (hE : 0 < E) (hν : 0 ≤ ν)
    (hframe : ∀ t ∈ Icc a b, ‖(A t).toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : (κ + loss + Ddiv / 2) * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2)) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∃ (B D T : ℝ → Packet →L[ℝ] Packet) (C : Packet →L[ℝ] Packet),
      (∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u)) ∧
      (∀ t ∈ Icc a b, ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂(volume : Measure V),
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) ∧
      (∀ (q : Fin 3 → 𝓢(V, ℝ)) (f : 𝓢(V, C³)), f.toLp 2 (volume : Measure V) ∈ packetFourierBand K →
        (physicalBesselSchwartzDrift 1 le_rfl q).comp C (f.toLp 2 (volume : Measure V)) =
          (schwartzDriftTransport q f).toLp 2 (volume : Measure V)) ∧
      (∀ t u, T t u =
        affineMatrixLpLift (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap
          (physicalBesselSchwartzDrift 1 le_rfl (ρ t)
            (C (affineFramePacketMetric (F t) u)))) ∧
      (∀ t u, (B t).adjoint u = P (D t (P u) +
        affineFramePacketStretch (F t) (F' t) (P u) + T t (P u) + R t (P u))) ∧
      ContinuousOn B (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ u ∈ packetFourierBand K, (B t).adjoint u ∈ packetFourierBand K) ∧
      ∀ t ∈ Icc a b, ∀ u ∈ packetFourierBand K,
        κ * ‖affineFramePacketMetric (F t) u‖ ^ 2 ≤
          ⟪affineFramePacketMetric (F t) u,
            affineFramePacketMetric (F t) ((B t).adjoint u -
              affineFramePacketStretch (F t) (F' t) u)⟫_ℝ := by
  obtain ⟨B₀, D, hsymbol, hB₀formula, hB₀, _hband₀, hgap₀⟩ := exists_affineBand_diffusionStretch_generator
    (κ := κ + loss + Ddiv / 2) hK A hAinv F F' hFinv hF' hr hE hν hframe hbandRadius hbudget
  obtain ⟨C, T, hrep, hTformula, hT, hskew⟩ := exists_continuousOn_affineBand_metricSchwartzDrift_work
    hK F hF hFinv ρ hρ hM hDdiv hbound hdiv
  have hsch (q : Fin 3 → 𝓢(V, ℝ)) (f : 𝓢(V, C³))
      (hf : f.toLp 2 (volume : Measure V) ∈ packetFourierBand K) :
      (physicalBesselSchwartzDrift 1 le_rfl q).comp C (f.toLp 2 (volume : Measure V)) =
        (schwartzDriftTransport q f).toLp 2 (volume : Measure V) :=
    physicalBesselSchwartzDrift_apply_schwartz le_rfl q f (hrep _ hf)
  let U (t : ℝ) : Packet →L[ℝ] Packet := T t + R t
  let Uadj (t : ℝ) : Packet →L[ℝ] Packet := (U t).adjoint
  let H (t : ℝ) : Packet →L[ℝ] Packet := B₀ t + Uadj t
  have hU : ContinuousOn U (Icc a b) := hT.add hR
  have hH : ContinuousOn H (Icc a b) := hB₀.add (continuousOn_realAdjoint U hU)
  have hHadj (t : ℝ) (u : Packet) : (H t).adjoint u = (B₀ t).adjoint u + T t u + R t u := by
    exact realAdjoint_add_adjoint (B₀ t) (T t) (R t) u
  have hgap (t : ℝ) (ht : t ∈ Icc a b) (u : Packet) (hu : u ∈ packetFourierBand K) :
      κ * ‖affineFramePacketMetric (F t) u‖ ^ 2 ≤
        ⟪affineFramePacketMetric (F t) u,
          affineFramePacketMetric (F t) ((H t).adjoint u -
            affineFramePacketStretch (F t) (F' t) u)⟫_ℝ := by
    let G := affineFramePacketMetric (F t)
    have hloss : -(loss * ‖G u‖ ^ 2) ≤ ⟪G u, G (R t u)⟫_ℝ := hRwork t ht u hu
    have heq : G ((H t).adjoint u - affineFramePacketStretch (F t) (F' t) u) =
        G ((B₀ t).adjoint u - affineFramePacketStretch (F t) (F' t) u) + G (T t u) + G (R t u) := by
      rw [hHadj]
      simp only [map_sub, map_add]
      abel
    change κ * ‖G u‖ ^ 2 ≤ ⟪G u, G ((H t).adjoint u - _)⟫_ℝ
    rw [heq, inner_add_right, inner_add_right]
    have hdrift := (abs_le.mp (hskew t ht u hu)).1
    have hbase := hgap₀ t ht u hu
    change (κ + loss + Ddiv / 2) * ‖G u‖ ^ 2 ≤
      ⟪G u, G ((B₀ t).adjoint u - affineFramePacketStretch (F t) (F' t) u)⟫_ℝ at hbase
    nlinarith only [hbase, hloss, hdrift]
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  let B (t : ℝ) := hilbertPaddedGalerkinOperator P (H t) 0
  have hcompressed := affine_annularCompression_preserves_metric_gap hK H hH F F' hgap
  have hPadj : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hformula (t : ℝ) (u : Packet) : (B t).adjoint u =
      P (D t (P u) + affineFramePacketStretch (F t) (F' t) (P u) + T t (P u) + R t (P u)) := by
    rw [padded_zero_adjoint_apply P (H t) hPadj u, hHadj, hB₀formula]
  exact ⟨B, D, T, C, hrep, hsymbol, hsch, hTformula, hformula,
    hcompressed.1, hcompressed.2.1, hcompressed.2.2⟩

end NavierStokes
