import AffineMetricBandLerayEnergy
import AffineDualDiffusionGap
import AffineDualDriftWork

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

set_option maxHeartbeats 7000000 in
/-- The metric-projected backward generator retains the annular
    diffusion gap after charging the cutoff-divergence work. -/
theorem affineMetricProjected_dual_gap
    {K : Set V} (hK : IsCompact K) {r E ν κ M Ddiv : ℝ}
    (A : V ≃L[ℝ] V) (F : Space ≃L[ℝ] Space)
    (B D S : Packet →L[ℝ] Packet) (C : Packet →L[ℝ] Packet)
    (hC : ∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u))
    (ρ : Fin 3 → 𝓢(V, ℝ)) (hM : 0 ≤ M) (hDdiv : 0 ≤ Ddiv)
    (hbound : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ Ddiv)
    (hr : 0 ≤ r) (hE : 0 < E) (hν : 0 ≤ ν) (hframe : ‖A.toContinuousLinearMap‖ ≤ E)
    (hbandRadius : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (hbudget : (κ + Ddiv / 2) * E ^ 2 ≤ ν * ((2 * Real.pi) ^ 2 * r ^ 2))
    (hD : ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (D u) : Packet) ξ = ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • (𝓕 u : Packet) ξ)
    (z : Packet) (hzband : z ∈ packetFourierBand K)
    (hzsol : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z = z)
    (hB : letI : CompleteSpace (packetFourierBand K) :=
        (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      let G := affinePhysicalLeray (affineFrameInverseTranspose F)
      let T := affineCompactBandDrift hK C ρ
      B.adjoint z = D z + P (L (G.adjoint (T.adjoint z - S.adjoint z)))) :
    κ * ‖affineFramePacketDualMetric F z‖ ^ 2 ≤
      ⟪affineFramePacketDualMetric F z,
        affineFramePacketDualMetric F (B.adjoint z + S.adjoint z)⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
  let G := affinePhysicalLeray (affineFrameInverseTranspose F)
  let H := affineFramePacketDualMetric F
  let T := affineCompactBandDrift hK C ρ
  have hproj := affineDualMetric_bandLeray_pairing hK.isClosed.measurableSet F z
    (T.adjoint z - S.adjoint z) hzband hzsol
  have heq : ⟪H z, H (B.adjoint z + S.adjoint z)⟫_ℝ =
      ⟪H z, H (D z)⟫_ℝ + ⟪H z, H (T.adjoint z)⟫_ℝ := by
    rw [hB]
    simp only [map_add, inner_add_right]
    rw [hproj]
    simp only [map_sub, inner_sub_right]
    ring
  have hdiff := affineFrame_dualMetric_diffusion_gap (κ := κ + Ddiv / 2)
    A hr hE hframe hν hbandRadius hbudget F z (D z) hzband (hD z hzband)
  have hwork := affineCompactBandDrift_dualMetric_work hK C hC ρ hM hDdiv hbound hdiv F z hzband
  change κ * ‖H z‖ ^ 2 ≤ ⟪H z, H (B.adjoint z + S.adjoint z)⟫_ℝ
  rw [heq]
  have hworkLower := (abs_le.mp hwork).1
  change (κ + Ddiv / 2) * ‖H z‖ ^ 2 ≤ ⟪H z, H (D z)⟫_ℝ at hdiff
  nlinarith only [hdiff, hworkLower]

end NavierStokes
