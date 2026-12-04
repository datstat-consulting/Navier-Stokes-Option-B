import AffineMetricGeneratorFixedCoordinate
import AffineMetricCorrectedGenerator
import AffineBandDriftCoordinateIndependent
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

set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
set_option maxHeartbeats 9000000 in
/-- A continuous annular generator with the affine Leray adjoint has the
    physical stretch and drift, preserves the solenoidal band, and has
    the dual metric gap. -/
theorem exists_affineMetric_boundedGenerator_with_coordinate
    {K : Set V} (hK : IsCompact K) {J : Set ℝ} (hJ : IsCompact J) {r E ν κ M Ddiv : ℝ}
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
    (hbudget : (κ + Ddiv / 2) * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2))
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u)) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    ∃ (B D : ℝ → Packet →L[ℝ] Packet) (Bcap : ℝ),
      0 ≤ Bcap ∧ (∀ t ∈ J, ‖B t‖ ≤ Bcap) ∧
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
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L
  obtain ⟨B, D, hsymbol, hformula, hB, hW, hgap⟩ :=
    exists_affineMetric_corrected_generator_with_coordinate hK A hAinv F F' hF hFinv hF' ρ hρ hM hDdiv
      hbound hdiv hr hE hν hframe hbandRadius hbudget C hC
  obtain ⟨Mgen, hMgen⟩ := hJ.exists_bound_of_continuousOn hB
  refine ⟨B, D, max 0 Mgen, le_max_left _ _, ?_, hsymbol, hformula, hB, hW, hgap⟩
  intro t ht
  exact (hMgen t ht).trans (le_max_right _ _)

end NavierStokes
