import AffineBandGeneratorUniform
import AffineStoppedAdjointResidual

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

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 8000000 in
/-- The stopped generator formula and metric decay give a projection
    residual bound with one band-dependent drift constant. The norm bound
    for the additional remainder stays explicit. -/
theorem exists_uniform_stopped_affineAdjoint_residual
    {K : Set V} (hK : IsCompact K) {a b ν Epressure radius jet Einv M Crem κ Emetric U : ℝ}
    (hab : a ≤ b) (hν : 0 ≤ ν) (hEp : 0 ≤ Epressure) (hradius : 0 ≤ radius)
    (hjet : 0 ≤ jet) (hEinv : 0 ≤ Einv) (hM : 0 ≤ M) (hCrem : 0 ≤ Crem)
    (hκ : 0 ≤ κ) (hEmetric : 0 ≤ Emetric) (hU : 0 ≤ U)
    (hKradius : ∀ ξ ∈ K, ‖ξ‖ ≤ radius)
    (A : ℝ → V ≃L[ℝ] V) (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ))
    (B D T R : ℝ → Packet →L[ℝ] Packet) (Ccoord : Packet →L[ℝ] Packet)
    (hAinv : ∀ t ∈ Icc a b, ‖(A t).symm.toContinuousLinearMap‖ ≤ Epressure)
    (hF' : ∀ t ∈ Icc a b, ‖F' t‖ ≤ jet)
    (hFinv : ∀ t ∈ Icc a b, ‖(F t).symm.toContinuousLinearMap‖ ≤ Einv)
    (hρ : ∀ t ∈ Icc a b, ∀ i y, |ρ t i y| ≤ M)
    (hR : ∀ t ∈ Icc a b, ‖R t‖ ≤ Crem)
    (hcoord : ∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (Ccoord u))
    (hD : ∀ t ∈ Icc a b, ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (D t u) : Packet) ξ =
        ((ν * (-affineMetricDiffusionSymbol (A t) ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ)
    (hT : ∀ t u, T t u =
      affineMatrixLpLift (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap
        (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (Ccoord (affineFramePacketMetric (F t) u))))
    (hframe : ∀ t ∈ Icc a b,
      ‖(affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap‖ ≤ Emetric)
    (hB : ContinuousOn B (Icc a b))
    (z : ℝ → Packet) (φ : Packet) (hterminal : z b = φ)
    (hφ : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) φ = φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((B t).adjoint (z t)) (Icc a b) t)
    (hdecay : ∀ t ∈ Icc a b, ‖affineFramePacketMetric (F t) (z t)‖ ≤
      Real.exp (-κ * (b - t)) * ‖affineFramePacketMetric (F b) φ‖)
    (y : ℝ → Packet) (hybound : ∀ t ∈ Icc a b, ‖y t‖ ≤ U) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    (∀ t u, (B t).adjoint u = P (D t (P u) +
      affineFramePacketStretch (F t) (F' t) (P u) + T t (P u) + R t (P u))) →
    ∃ Cdrift ≥ (0 : ℝ),
      let C := ν * (2 * Real.pi) ^ 2 * (Epressure * radius) ^ 2 +
        ‖complexAffineOperator‖ * ((‖spatialTranspose‖ * jet) * (‖spatialTranspose‖ * Einv)) +
        Cdrift * M + Crem
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      let residual (t : ℝ) := L ((B t).adjoint (z t - L (z t)))
      let Z := Emetric * ‖affineFramePacketMetric (F b) φ‖
      ∀ q ∈ Icc a b,
        |∫ t in q..b, ⟪y t, residual t⟫_ℝ| ≤ 2 * U * C ^ 2 * Z * (b - q) ^ 2 := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P hformula
  obtain ⟨Cdrift, hCdrift, hgen⟩ := exists_uniform_affineBand_generator_norm hK
    (J := Icc a b) hν hEp hradius hjet hEinv hM hCrem hKradius
  refine ⟨Cdrift, hCdrift, ?_⟩
  intro C L residual Z
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hBbound : ∀ t ∈ Icc a b, ‖B t‖ ≤ C :=
    hgen A F F' ρ B D T R Ccoord hAinv hF' hFinv hρ hR hcoord hD hT hformula
  have hres := affine_stoppedAdjoint_projected_residual_shortWindow hab hκ hEmetric hC hU
    F hframe B hB hBbound z φ hterminal hφ hz hdecay y hybound
  exact hres.2.2

end NavierStokes
