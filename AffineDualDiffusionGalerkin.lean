import AffineDualDiffusionGenerator
import AffineDualBandAdjointDecay

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- On a matrix-compatible annular Galerkin section, positive diffusion
    and the physical backward stretch give dual-metric decay. -/
theorem exists_affineBand_dualDiffusion_galerkin_decay
    {K : Set V} (hK : IsCompact K) {a b r E ν κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (Q : Packet →L[ℝ] Packet) (hQadj : Q.adjoint = Q) (hQidem : ∀ x, Q (Q x) = Q x)
    (hQmatrix : ∀ (M : MatrixMap) x, Q (M.compLpL 2 vol x) = M.compLpL 2 vol (Q x))
    (hQband : ∀ x ∈ packetFourierBand K, Q x ∈ packetFourierBand K)
    (A : ℝ → V ≃L[ℝ] V)
    (hAinv : ContinuousOn (fun t => (A t).symm.toContinuousLinearMap) (Icc a b))
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b))
    (hF' : ContinuousOn F' (Icc a b))
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) (F' t) (Icc a b) t)
    (hr : 0 ≤ r) (hE : 0 < E) (hν : 0 ≤ ν)
    (hframe : ∀ t ∈ Icc a b, ‖(A t).toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : κ * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2))
    (padding : ℝ) (φ : Packet) (hφW : φ ∈ packetFourierBand K) (hφ : Q φ = φ) :
    ∃ (B D : ℝ → Packet →L[ℝ] Packet) (z : ℝ → Packet),
      (∀ t ∈ Icc a b, ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
        (𝓕 (D t u) : Packet) ξ =
          ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ) ∧
      (∀ t u, (B t).adjoint u = D t u - (affineFramePacketStretch (F t) (F' t)).adjoint u) ∧
      ContinuousOn B (Icc a b) ∧ z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z
        ((hilbertPaddedGalerkinOperator Q (B t) padding).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, z t ∈ packetFourierBand K) ∧
      (∀ t ∈ Icc a b, Q (z t) = z t) ∧
      (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
        Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) ∧
      (∫ t in a..b, ‖affineFramePacketDualMetric (F t) (z t)‖ ^ 2) ≤
        ‖affineFramePacketDualMetric (F b) φ‖ ^ 2 / (2 * κ) := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  obtain ⟨B, D, hsymbol, hformula, hB, hband, hgap⟩ :=
    exists_affineBand_dualDiffusionStretch_generator hK A hAinv F F' hFinv hF'
      hr hE hν hframe hbandRadius hbudget
  have hgap' (t : ℝ) (ht : t ∈ Icc a b) (x : Packet) (hx : x ∈ packetFourierBand K) (_hQx : Q x = x) :
      κ * ‖affineFramePacketDualMetric (F t) x‖ ^ 2 ≤
        ⟪affineFramePacketDualMetric (F t) x,
          affineFramePacketDualMetric (F t) ((B t).adjoint x +
            (affineFramePacketStretch (F t) (F' t)).adjoint x)⟫_ℝ :=
    hgap t ht x hx
  obtain ⟨z, hz, hevol, hzW, hsection, hdecay, hsquare⟩ :=
    exists_affineFrame_dualBand_adjoint_decay hab hκ (packetFourierBand K) Q hQadj hQidem hQband
      hQmatrix B hB padding hband F F' hF hgap' φ hφW hφ
  exact ⟨B, D, z, hsymbol, hformula, hB, hz, hevol, hzW, hsection, hdecay, hsquare⟩

end NavierStokes
