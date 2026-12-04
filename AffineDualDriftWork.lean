import AffineBandDriftAdjoint
import AffineBandDriftMatrixBridge
import AffineDualFrameStretch
import AffineSobolevDriftWorkBound
import AffineMatrixBandCommutation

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

/-- Forward cutoff transport compressed to a fixed Fourier band. -/
noncomputable def affineCompactBandDrift {K : Set V} (hK : IsCompact K)
    (C : Packet →L[ℝ] Packet) (ρ : Fin 3 → 𝓢(V, ℝ)) : Packet →L[ℝ] Packet := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  exact P.comp ((physicalBesselSchwartzDrift 1 le_rfl ρ).comp (C.comp P))

set_option maxHeartbeats 6000000 in
/-- A scalar drift compressed to the band commutes with constant matrices. -/
theorem affineCompactBandDrift_commutes_matrix {K : Set V} (hK : IsCompact K)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u))
    (ρ : Fin 3 → 𝓢(V, ℝ)) (M : C³ →L[ℂ] C³) (u : Packet) :
    affineCompactBandDrift hK C ρ (M.compLpL 2 vol u) =
      M.compLpL 2 vol (affineCompactBandDrift hK C ρ u) := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  have hband : P u ∈ packetFourierBand K := (packetFourierBand K).starProjection_apply_mem u
  change P (physicalBesselSchwartzDrift 1 le_rfl ρ (C (P (M.compLpL 2 vol u)))) =
    M.compLpL 2 vol (P (physicalBesselSchwartzDrift 1 le_rfl ρ (C (P u))))
  rw [packetFourierBand_projection_commutes hK.isClosed.measurableSet M u,
    bandSobolevCoordinate_compLpL C hC M (P u) hband, physicalBesselSchwartzDrift_compLpL,
    packetFourierBand_projection_commutes hK.isClosed.measurableSet]

set_option maxHeartbeats 6000000 in
/-- The compressed backward drift is the negative transport plus the
    explicit negative cutoff-divergence multiplier. -/
theorem affineCompactBandDrift_adjoint_apply {K : Set V} (hK : IsCompact K)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u))
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B) (v : Packet) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    (affineCompactBandDrift hK C ρ).adjoint v =
      -P (physicalBesselSchwartzDrift 1 le_rfl ρ (C (P v))) -
        P (schwartzRealL2Multiplier (schwartzDriftDivergence ρ) (P v)) := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h := compactBand_physicalDrift_adjoint_pairing hK C hC ρ hM hB hρ hdiv u v
  change ⟪affineCompactBandDrift hK C ρ u, v⟫_ℝ = _ at h
  simpa only [inner_sub_right, inner_neg_right] using h

set_option maxHeartbeats 6000000 in
/-- The backward cutoff drift costs at most half its divergence bound
    in the dual affine metric. -/
theorem affineCompactBandDrift_dualMetric_work {K : Set V} (hK : IsCompact K)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ u ∈ packetFourierBand K, RepresentsFourierSobolev 1 u (C u))
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    (F : Space ≃L[ℝ] Space) (u : Packet) (hu : u ∈ packetFourierBand K) :
    |⟪affineFramePacketDualMetric F u,
      affineFramePacketDualMetric F ((affineCompactBandDrift hK C ρ).adjoint u)⟫_ℝ| ≤
      (B / 2) * ‖affineFramePacketDualMetric F u‖ ^ 2 := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  let T := affineCompactBandDrift hK C ρ
  let Mdual := (affineFrameInverseTranspose F).symm.toContinuousLinearMap.adjoint
  let H := affineFramePacketDualMetric F
  have hH : H = affineMatrixLpLift Mdual :=
    affinePointwiseOperator_adjoint (affineFrameInverseTranspose F).symm.toContinuousLinearMap
  have hHadj : H.adjoint = affineMatrixLpLift Mdual.adjoint := by
    rw [hH]
    exact affinePointwiseOperator_adjoint Mdual
  have hcomm (v : Packet) : T (H.adjoint v) = H.adjoint (T v) := by
    rw [hHadj]
    exact affineCompactBandDrift_commutes_matrix hK C hC ρ Mdual.adjoint v
  have hband : H u ∈ packetFourierBand K := by
    rw [hH]
    exact packetFourierBand_compLpL K Mdual hu
  have hPfix : P (H u) = H u := (Submodule.starProjection_eq_self_iff).2 hband
  have hPadj : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hwork : ⟪H u, H (T.adjoint u)⟫_ℝ =
      ⟪H u, physicalBesselSchwartzDrift 1 le_rfl ρ (C (H u))⟫_ℝ := by
    calc
      _ = ⟪H.adjoint (H u), T.adjoint u⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_left H (T.adjoint u) (H u)).symm
      _ = ⟪T (H.adjoint (H u)), u⟫_ℝ := ContinuousLinearMap.adjoint_inner_right T _ _
      _ = ⟪H.adjoint (T (H u)), u⟫_ℝ := by rw [hcomm]
      _ = ⟪T (H u), H u⟫_ℝ := ContinuousLinearMap.adjoint_inner_left H u (T (H u))
      _ = ⟪H u, T (H u)⟫_ℝ := real_inner_comm _ _
      _ = ⟪H u, P (physicalBesselSchwartzDrift 1 le_rfl ρ (C (H u)))⟫_ℝ := by
        change ⟪H u, P (physicalBesselSchwartzDrift 1 le_rfl ρ (C (P (H u))))⟫_ℝ = _
        rw [hPfix]
      _ = _ := by
        have h := ContinuousLinearMap.adjoint_inner_right P (H u)
          (physicalBesselSchwartzDrift 1 le_rfl ρ (C (H u)))
        rw [hPadj, hPfix] at h
        exact h
  rw [hwork]
  exact abs_real_inner_physicalBesselSchwartzDrift_le ρ hM hB hρ hdiv (hC _ hband)

end NavierStokes
