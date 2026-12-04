import AffineBandDiffusionCancellation
import AffineDualDriftWork

open MeasureTheory Set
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

set_option maxHeartbeats 6000000 in
/-- The physical diffusion cancels the backward diffusion. Stretch and
    transport leave exactly the displayed Leray-projection defects. -/
theorem affineDualLinearBalance_projection_defects
    {K : Set V} (A : V ≃L[ℝ] V) (ν : ℝ) (B D S T : Packet →L[ℝ] Packet)
    (hD : ∀ w ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (D w) : Packet) ξ = ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • (𝓕 w : Packet) ξ)
    (u v z : Packet) (hv : RepresentsFourierSobolev 2 u v) (hz : z ∈ packetFourierBand K)
    (hB : B.adjoint z = D z - S.adjoint z + T.adjoint z) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    ⟪B (L u), z⟫_ℝ + ⟪S u, L z⟫_ℝ + ⟪ν • affinePhysicalMetricDiffusion A v, L z⟫_ℝ -
        ⟪u, T.adjoint (L z)⟫_ℝ =
      ⟪S (u - L u), L z⟫_ℝ - ⟪S (L u), z - L z⟫_ℝ +
        ⟪u, L (T.adjoint z) - T.adjoint (L z)⟫_ℝ := by
  intro L
  have hLadj : L.adjoint = L := affineEuclideanLeray_selfAdjoint
  have hLband : L z ∈ packetFourierBand K := affinePhysicalLeray_mem_packetFourierBand _ K hz
  have hDpair : ⟪L u, D z⟫_ℝ = ⟪u, D (L z)⟫_ℝ := by
    have h := (ContinuousLinearMap.adjoint_inner_right L u (D z)).symm
    rw [hLadj] at h
    change ⟪L u, D z⟫_ℝ = ⟪u, L (D z)⟫_ℝ at h
    have hc : L (D z) = D (L z) :=
      affineBandDiffusion_commutes_leray A ν D hD (ContinuousLinearEquiv.refl ℂ C³) z hz
    rw [hc] at h
    exact h
  have hSpair : ⟪L u, S.adjoint z⟫_ℝ = ⟪S (L u), z⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right S (L u) z
  have hTpair : ⟪L u, T.adjoint z⟫_ℝ = ⟪u, L (T.adjoint z)⟫_ℝ := by
    have h := (ContinuousLinearMap.adjoint_inner_right L u (T.adjoint z)).symm
    rwa [hLadj] at h
  have hgen : ⟪B (L u), z⟫_ℝ =
      ⟪u, D (L z)⟫_ℝ - ⟪S (L u), z⟫_ℝ + ⟪u, L (T.adjoint z)⟫_ℝ := by
    calc
      _ = ⟪L u, B.adjoint z⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right B (L u) z).symm
      _ = _ := by rw [hB, inner_add_right, inner_sub_right, hDpair, hSpair, hTpair]
  have hdiff := affinePhysicalMetricDiffusion_band_pairing A ν D hD u v (L z) hv hLband
  rw [hgen, hdiff]
  simp only [map_sub, inner_sub_left, inner_sub_right]
  ring

end NavierStokes
