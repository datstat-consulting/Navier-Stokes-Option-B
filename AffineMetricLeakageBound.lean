import AffineMetricProjectedLinearBalance
import AffineDualDriftWork

open MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 6000000 in
/-- Stretch and drift leakage are controlled by the affine cutoff defect
    and the part of the field outside the annular projection. -/
theorem affineMetricProjected_leakage_bound
    (P G S T : Packet →L[ℝ] Packet) (u w : Packet) :
    |⟪S (u - G u), w⟫_ℝ + ⟪S (G (u - P u)), w⟫_ℝ -
        ⟪u - G u, T.adjoint w⟫_ℝ - ⟪G (u - P u), T.adjoint w⟫_ℝ| ≤
      (‖S‖ * ‖w‖ + ‖T.adjoint w‖) * (‖u - G u‖ + ‖G‖ * ‖u - P u‖) := by
  let a := u - G u
  let b := G (u - P u)
  let c := T.adjoint w
  have hb : ‖b‖ ≤ ‖G‖ * ‖u - P u‖ := G.le_opNorm _
  have hs (x : Packet) : |⟪S x, w⟫_ℝ| ≤ (‖S‖ * ‖w‖) * ‖x‖ := by
    calc
      _ ≤ ‖S x‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖x‖) * ‖w‖ := mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg _)
      _ = _ := by ring
  have ha := abs_real_inner_le_norm a c
  have hc := abs_real_inner_le_norm b c
  have habs := abs_sub (⟪S a, w⟫_ℝ + ⟪S b, w⟫_ℝ - ⟪a, c⟫_ℝ) ⟪b, c⟫_ℝ
  have habs' := abs_sub (⟪S a, w⟫_ℝ + ⟪S b, w⟫_ℝ) ⟪a, c⟫_ℝ
  have hadd := abs_add_le (⟪S a, w⟫_ℝ) ⟪S b, w⟫_ℝ
  have hsA := hs a
  have hsB := hs b
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ ‖S‖ * ‖w‖ + ‖c‖ by positivity)
  change |⟪S a, w⟫_ℝ + ⟪S b, w⟫_ℝ - ⟪a, c⟫_ℝ - ⟪b, c⟫_ℝ| ≤
    (‖S‖ * ‖w‖ + ‖c‖) * (‖a‖ + ‖G‖ * ‖u - P u‖)
  nlinarith only [habs, habs', hadd, hsA, hsB, ha, hc, hm]


set_option maxHeartbeats 6000000 in
/-- When the adjoint stretch and drift probes are annular, only the
    annular part of the affine cutoff defect enters the leakage. -/
theorem affineMetricProjected_annular_leakage_bound
    (P G S T : Packet →L[ℝ] Packet) (u w : Packet)
    (hPadj : P.adjoint = P)
    (hS : P (S.adjoint w) = S.adjoint w)
    (hT : P (T.adjoint w) = T.adjoint w) :
    |⟪S (u - G u), w⟫_ℝ + ⟪S (G (u - P u)), w⟫_ℝ -
        ⟪u - G u, T.adjoint w⟫_ℝ - ⟪G (u - P u), T.adjoint w⟫_ℝ| ≤
      (‖S‖ * ‖w‖ + ‖T.adjoint w‖) * (‖P (u - G u)‖ + ‖G‖ * ‖u - P u‖) := by
  let a := P (u - G u)
  let b := G (u - P u)
  let c := T.adjoint w
  have hpair (x y : Packet) (hy : P y = y) : ⟪x, y⟫_ℝ = ⟪P x, y⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right P x y
    rw [hPadj] at h
    calc
      _ = ⟪x, P y⟫_ℝ := congrArg (fun v : Packet => ⟪x, v⟫_ℝ) hy.symm
      _ = _ := h
  have hsproj : ⟪S (u - G u), w⟫_ℝ = ⟪S a, w⟫_ℝ := by
    calc
      _ = ⟪u - G u, S.adjoint w⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right S _ _).symm
      _ = ⟪a, S.adjoint w⟫_ℝ := hpair _ _ hS
      _ = _ := ContinuousLinearMap.adjoint_inner_right S a w
  have htproj : ⟪u - G u, T.adjoint w⟫_ℝ = ⟪a, c⟫_ℝ := hpair _ _ hT
  have hb : ‖b‖ ≤ ‖G‖ * ‖u - P u‖ := G.le_opNorm _
  have hs (x : Packet) : |⟪S x, w⟫_ℝ| ≤ (‖S‖ * ‖w‖) * ‖x‖ := by
    calc
      _ ≤ ‖S x‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖x‖) * ‖w‖ := mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg _)
      _ = _ := by ring
  have ha := abs_real_inner_le_norm a c
  have hc := abs_real_inner_le_norm b c
  have habs := abs_sub (⟪S a, w⟫_ℝ + ⟪S b, w⟫_ℝ - ⟪a, c⟫_ℝ) ⟪b, c⟫_ℝ
  have habs' := abs_sub (⟪S a, w⟫_ℝ + ⟪S b, w⟫_ℝ) ⟪a, c⟫_ℝ
  have hadd := abs_add_le (⟪S a, w⟫_ℝ) ⟪S b, w⟫_ℝ
  have hsA := hs a
  have hsB := hs b
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ ‖S‖ * ‖w‖ + ‖c‖ by positivity)
  rw [hsproj, htproj]
  change |⟪S a, w⟫_ℝ + ⟪S b, w⟫_ℝ - ⟪a, c⟫_ℝ - ⟪b, c⟫_ℝ| ≤
    (‖S‖ * ‖w‖ + ‖c‖) * (‖a‖ + ‖G‖ * ‖u - P u‖)
  nlinarith only [habs, habs', hadd, hsA, hsB, ha, hc, hm]


set_option maxHeartbeats 6000000 in
/-- The stretch and compressed drift probes satisfy the annular hypothesis
    for every annular test; no smallness of the cutoff defect is assumed. -/
theorem affineMetricProjected_physical_leakage_bound
    {K : Set V} (hK : IsCompact K) (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (ρ : Fin 3 → 𝓢(V, ℝ)) {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hbound : ∀ i y, |ρ i y| ≤ D) (hdiv : ∀ y, |schwartzDriftDivergence ρ y| ≤ E)
    (u w : Packet) (hw : w ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let G := affinePhysicalLeray (affineFrameInverseTranspose F)
    let S := affineFramePacketStretch F F'
    let T := affineCompactBandDrift hK C ρ
    |⟪S (u - G u), w⟫_ℝ + ⟪S (G (u - P u)), w⟫_ℝ -
        ⟪u - G u, T.adjoint w⟫_ℝ - ⟪G (u - P u), T.adjoint w⟫_ℝ| ≤
      (‖S‖ * ‖w‖ + ‖T.adjoint w‖) * (‖P (u - G u)‖ + ‖G‖ * ‖u - P u‖) := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P G S T
  have hPadj : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hSband : S.adjoint w ∈ packetFourierBand K := by
    let M := complexAffineOperator ((spatialTranspose F').comp
      (spatialTranspose F.symm.toContinuousLinearMap))
    have hSadj : S.adjoint = affineMatrixLpLift M.adjoint := affinePointwiseOperator_adjoint M
    rw [hSadj]
    change M.adjoint.compLpL 2 (volume : Measure V) w ∈ packetFourierBand K
    exact packetFourierBand_compLpL K _ hw
  have hTband : T.adjoint w ∈ packetFourierBand K := by
    have ht := affineCompactBandDrift_adjoint_apply hK C hC ρ hD hE hbound hdiv w
    change T.adjoint w = _ at ht
    rw [ht]
    exact (packetFourierBand K).sub_mem
      ((packetFourierBand K).neg_mem ((packetFourierBand K).starProjection_apply_mem _))
      ((packetFourierBand K).starProjection_apply_mem _)
  exact affineMetricProjected_annular_leakage_bound P G S T u w hPadj
    ((Submodule.starProjection_eq_self_iff).2 hSband)
    ((Submodule.starProjection_eq_self_iff).2 hTband)

end NavierStokes
