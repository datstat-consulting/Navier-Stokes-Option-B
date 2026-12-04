import AffineMetricDriftStretch

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- A chart-vector Jacobian acts on a one-form via the metric: after
    raising the index, apply the Jacobian, then lower the index again. -/
noncomputable def affineMetricChartDriftGradientStretch
    (F : Space ≃L[ℝ] Space) (ρ : Fin 3 → 𝓢(V, ℝ)) : Packet →L[ℝ] Packet :=
  (affineMatrixLpLift (affineFrameInverseTranspose F).symm.toContinuousLinearMap).comp
    ((affineMatrixLpLift (complexAffineOperator F.toContinuousLinearMap)).comp
      ((schwartzDriftGradientStretch ρ).comp
        ((affineMatrixLpLift (complexAffineOperator F.symm.toContinuousLinearMap)).comp
          (affineFramePacketMetric F))))

set_option maxHeartbeats 5000000 in
/-- The one-form Jacobian stretch is continuous, and its work is bounded
    in the affine metric by the frame norms and drift Jacobian bound. -/
theorem affineMetricChartDriftGradientStretch_properties
    {J : Set ℝ} (F : ℝ → Space ≃L[ℝ] Space)
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) J)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (hρ : ContinuousOn ρ J)
    {D L I : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (hI : 0 ≤ I)
    (hgrad : ∀ t ∈ J, ∀ i j : Fin 3, ∀ y, |(∂ₛ (e i) (ρ t j)) y| ≤ D)
    (hLbound : ∀ t ∈ J, ‖affineMatrixLpLift (complexAffineOperator (F t).toContinuousLinearMap)‖ ≤ L)
    (hIbound : ∀ t ∈ J, ‖affineMatrixLpLift (complexAffineOperator (F t).symm.toContinuousLinearMap)‖ ≤ I) :
    ContinuousOn (fun t => affineMetricChartDriftGradientStretch (F t) (ρ t)) J ∧
    ∀ t ∈ J, ∀ u : Packet,
      -((L * (9 * D) * I) * ‖affineFramePacketMetric (F t) u‖ ^ 2) ≤
        ⟪affineFramePacketMetric (F t) u,
          affineFramePacketMetric (F t) (affineMetricChartDriftGradientStretch (F t) (ρ t) u)⟫_ℝ := by
  let G (t : ℝ) := affineFramePacketMetric (F t)
  let Gi (t : ℝ) := affineMatrixLpLift (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap
  let A (t : ℝ) := affineMatrixLpLift (complexAffineOperator (F t).toContinuousLinearMap)
  let Ai (t : ℝ) := affineMatrixLpLift (complexAffineOperator (F t).symm.toContinuousLinearMap)
  let S (t : ℝ) := schwartzDriftGradientStretch (ρ t)
  have hG : ContinuousOn G J := by
    exact affineMatrixLpLift.continuous.comp_continuousOn
      (complexAffineOperator.continuous.comp_continuousOn
        (spatialTranspose.continuous.comp_continuousOn hFinv))
  have hGi : ContinuousOn Gi J := by
    change ContinuousOn (fun t => affineMatrixLpLift
      (complexAffineOperator (spatialTranspose (F t).toContinuousLinearMap))) J
    exact affineMatrixLpLift.continuous.comp_continuousOn
      (complexAffineOperator.continuous.comp_continuousOn
        (spatialTranspose.continuous.comp_continuousOn hF))
  have hA : ContinuousOn A J := affineMatrixLpLift.continuous.comp_continuousOn
    (complexAffineOperator.continuous.comp_continuousOn hF)
  have hAi : ContinuousOn Ai J := affineMatrixLpLift.continuous.comp_continuousOn
    (complexAffineOperator.continuous.comp_continuousOn hFinv)
  have hS : ContinuousOn S J := continuousOn_schwartzDriftGradientStretch ρ hρ
  have hinv (t : ℝ) (w : Packet) : G t (Gi t w) = w := by
    let B := affineFrameInverseTranspose (F t)
    change affineMatrixLpLift B.toContinuousLinearMap (affineMatrixLpLift B.symm.toContinuousLinearMap w) = w
    rw [← affineMatrixLpLift_comp_apply]
    have hB : B.toContinuousLinearMap.comp B.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ C³ := by
      apply ContinuousLinearMap.ext
      intro x
      exact B.apply_symm_apply x
    rw [hB]
    exact affinePointwiseOperatorFamily_id w
  refine ⟨hGi.clm_comp (hA.clm_comp (hS.clm_comp (hAi.clm_comp hG))), ?_⟩
  intro t ht u
  change -((L * (9 * D) * I) * ‖G t u‖ ^ 2) ≤
    ⟪G t u, G t (Gi t (A t (S t (Ai t (G t u)))))⟫_ℝ
  rw [hinv]
  have hAiNorm : ‖Ai t (G t u)‖ ≤ I * ‖G t u‖ := (Ai t).le_of_opNorm_le (hIbound t ht) _
  have hSNorm : ‖S t (Ai t (G t u))‖ ≤ (9 * D) * ‖Ai t (G t u)‖ :=
    norm_schwartzDriftGradientStretch_le (ρ t) hD (hgrad t ht) _
  have hANorm : ‖A t (S t (Ai t (G t u)))‖ ≤ L * ‖S t (Ai t (G t u))‖ :=
    (A t).le_of_opNorm_le (hLbound t ht) _
  have hnorm : ‖A t (S t (Ai t (G t u)))‖ ≤ (L * (9 * D) * I) * ‖G t u‖ := by
    calc
      _ ≤ L * ‖S t (Ai t (G t u))‖ := hANorm
      _ ≤ L * ((9 * D) * ‖Ai t (G t u)‖) := mul_le_mul_of_nonneg_left hSNorm hL
      _ ≤ L * ((9 * D) * (I * ‖G t u‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAiNorm (by positivity)) hL
      _ = _ := by ring
  have hpair := abs_real_inner_le_norm (G t u) (A t (S t (Ai t (G t u))))
  have hlow := neg_abs_le ⟪G t u, A t (S t (Ai t (G t u)))⟫_ℝ
  have hmul := mul_le_mul_of_nonneg_left hnorm (norm_nonneg (G t u))
  nlinarith only [hpair, hlow, hmul]

end NavierStokes
