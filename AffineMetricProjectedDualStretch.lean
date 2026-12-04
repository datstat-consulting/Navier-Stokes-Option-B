import AffineLerayCommonKernel
import AffineProjectedDualStretch

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- With the affine Leray adjoint in the backward stretch, the uncancelled
    terms are the affine cutoff defect and the off-band field. -/
theorem affineMetricProjected_dualStretch_pairing
    {K : Set V} (hK : MeasurableSet K) (D : C³ ≃L[ℂ] C³) (B S : Packet →L[ℝ] Packet)
    (u z : Packet) (hz : z ∈ packetFourierBand K)
    (hB : letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      let G := affinePhysicalLeray D
      B.adjoint z = P (L (-(G.adjoint (S.adjoint (L (P z))))))) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let G := affinePhysicalLeray D
    ⟪B (L u), z⟫_ℝ + ⟪S u, L z⟫_ℝ =
      ⟪S (u - G u), L z⟫_ℝ + ⟪S (G (u - P u)), L z⟫_ℝ := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  intro P L G
  have hpz : P z = z := (Submodule.starProjection_eq_self_iff).2 hz
  have hPadj : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hLadj : L.adjoint = L := affineEuclideanLeray_selfAdjoint
  have hPLu : L (P (L u)) = P (L u) := by
    have h := affineEuclideanLeray_commutes_bandProjection hK (L u)
    change P (L (L u)) = L (P (L u)) at h
    rw [affinePhysicalLeray_idempotent] at h
    exact h.symm
  have hpairP (x y : Packet) : ⟪x, P y⟫_ℝ = ⟪P x, y⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right P x y
    rw [hPadj] at h
    exact h
  have hpairL (x y : Packet) : ⟪x, L y⟫_ℝ = ⟪L x, y⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right L x y
    rw [hLadj] at h
    exact h
  have hgen : ⟪B (L u), z⟫_ℝ = -⟪S (G (P (L u))), L z⟫_ℝ := by
    calc
      _ = ⟪L u, B.adjoint z⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right B (L u) z).symm
      _ = ⟪L u, P (L (-(G.adjoint (S.adjoint (L z)))))⟫_ℝ := by rw [hB, hpz]
      _ = ⟪P (L u), L (-(G.adjoint (S.adjoint (L z))))⟫_ℝ := hpairP _ _
      _ = ⟪L (P (L u)), -(G.adjoint (S.adjoint (L z)))⟫_ℝ := hpairL _ _
      _ = ⟪P (L u), -(G.adjoint (S.adjoint (L z)))⟫_ℝ := by rw [hPLu]
      _ = -⟪S (G (P (L u))), L z⟫_ℝ := by
        rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_right]
        rfl
  have hrec : G (P (L u)) = G (P u) := by
    rw [affineEuclideanLeray_commutes_bandProjection hK u,
      affinePhysicalLeray_comp_commonKernel]
  rw [hgen, hrec]
  simp only [map_sub, inner_sub_left]
  ring

end NavierStokes
