import AffineLerayCommonKernel
import AffineBandDiffusionCancellation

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

set_option maxHeartbeats 7000000 in
/-- In the metric-projected linear balance, diffusion cancels and the
    remaining stretch and transport are paired only with the affine
    cutoff defect and off-band field. -/
theorem affineMetricProjected_linearBalance
    {K : Set V} (hK : MeasurableSet K) (A : V ≃L[ℝ] V) (ν : ℝ)
    (Gframe : C³ ≃L[ℂ] C³) (B D S T : Packet →L[ℝ] Packet)
    (hD : ∀ w ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (D w) : Packet) ξ = ((ν * (-affineMetricDiffusionSymbol A ξ) : ℝ) : ℂ) • (𝓕 w : Packet) ξ)
    (u v z : Packet) (hv : RepresentsFourierSobolev 2 u v) (hz : z ∈ packetFourierBand K)
    (hB : letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      let G := affinePhysicalLeray Gframe
      B.adjoint z = D z + P (L (-(G.adjoint (S.adjoint (L (P z)))) +
        G.adjoint (T.adjoint (L (P z)))))) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let G := affinePhysicalLeray Gframe
    ⟪B (L u), z⟫_ℝ + ⟪S u, L z⟫_ℝ + ⟪ν • affinePhysicalMetricDiffusion A v, L z⟫_ℝ -
        ⟪u, T.adjoint (L z)⟫_ℝ =
      ⟪S (u - G u), L z⟫_ℝ + ⟪S (G (u - P u)), L z⟫_ℝ -
        ⟪u - G u, T.adjoint (L z)⟫_ℝ - ⟪G (u - P u), T.adjoint (L z)⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  intro P L G
  have hpz : P z = z := (Submodule.starProjection_eq_self_iff).2 hz
  have hPadj : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hLadj : L.adjoint = L := affineEuclideanLeray_selfAdjoint
  have hLband : L z ∈ packetFourierBand K := affinePhysicalLeray_mem_packetFourierBand _ K hz
  have hPLu : L (P (L u)) = P (L u) := by
    have h := affineEuclideanLeray_commutes_bandProjection hK (L u)
    change P (L (L u)) = L (P (L u)) at h
    rw [affinePhysicalLeray_idempotent] at h
    exact h.symm
  have hrec : G (P (L u)) = G (P u) := by
    rw [affineEuclideanLeray_commutes_bandProjection hK u, affinePhysicalLeray_comp_commonKernel]
  have hpairP (x y : Packet) : ⟪x, P y⟫_ℝ = ⟪P x, y⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right P x y
    rw [hPadj] at h
    exact h
  have hpairL (x y : Packet) : ⟪x, L y⟫_ℝ = ⟪L x, y⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right L x y
    rw [hLadj] at h
    exact h
  have hpair (x : Packet) : ⟪L u, P (L (G.adjoint x))⟫_ℝ = ⟪G (P u), x⟫_ℝ := by
    calc
      _ = ⟪P (L u), L (G.adjoint x)⟫_ℝ := hpairP _ _
      _ = ⟪L (P (L u)), G.adjoint x⟫_ℝ := hpairL _ _
      _ = ⟪P (L u), G.adjoint x⟫_ℝ := by rw [hPLu]
      _ = ⟪G (P (L u)), x⟫_ℝ := ContinuousLinearMap.adjoint_inner_right G _ _
      _ = _ := by rw [hrec]
  have hDpair : ⟪L u, D z⟫_ℝ = ⟪u, D (L z)⟫_ℝ := by
    have h := (ContinuousLinearMap.adjoint_inner_right L u (D z)).symm
    rw [hLadj] at h
    change ⟪L u, D z⟫_ℝ = ⟪u, L (D z)⟫_ℝ at h
    have hc : L (D z) = D (L z) :=
      affineBandDiffusion_commutes_leray A ν D hD (ContinuousLinearEquiv.refl ℂ C³) z hz
    rw [hc] at h
    exact h
  have hSterm : ⟪L u, P (L (-(G.adjoint (S.adjoint (L z)))))⟫_ℝ =
      -⟪S (G (P u)), L z⟫_ℝ := by
    calc
      _ = -⟪L u, P (L (G.adjoint (S.adjoint (L z))))⟫_ℝ := by
        simp only [map_neg, inner_neg_right]
      _ = -⟪G (P u), S.adjoint (L z)⟫_ℝ := congrArg Neg.neg (hpair _)
      _ = _ := congrArg Neg.neg (ContinuousLinearMap.adjoint_inner_right S (G (P u)) (L z))
  have hTterm : ⟪L u, P (L (G.adjoint (T.adjoint (L z))))⟫_ℝ =
      ⟪G (P u), T.adjoint (L z)⟫_ℝ := hpair _
  have hgen : ⟪B (L u), z⟫_ℝ =
      ⟪u, D (L z)⟫_ℝ - ⟪S (G (P u)), L z⟫_ℝ + ⟪G (P u), T.adjoint (L z)⟫_ℝ := by
    calc
      _ = ⟪L u, B.adjoint z⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right B (L u) z).symm
      _ = ⟪L u, D z⟫_ℝ + ⟪L u, P (L (-(G.adjoint (S.adjoint (L z)))))⟫_ℝ +
          ⟪L u, P (L (G.adjoint (T.adjoint (L z))))⟫_ℝ := by
        rw [hB, hpz]
        simp only [map_add, inner_add_right]
        ring
      _ = _ := by rw [hDpair, hSterm, hTterm]; ring
  have hdiff := affinePhysicalMetricDiffusion_band_pairing A ν D hD u v (L z) hv hLband
  rw [hgen, hdiff]
  simp only [map_sub, inner_sub_left]
  ring

end NavierStokes
