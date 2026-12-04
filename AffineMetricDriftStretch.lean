import AffineSchwartzDriftStretch
import AffineFrameAdjointDecay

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

/-- The physical Jacobian stretch transported to affine one-form packets. -/
noncomputable def affineMetricDriftGradientStretch
    (F : Space ≃L[ℝ] Space) (ρ : Fin 3 → 𝓢(V, ℝ)) : Packet →L[ℝ] Packet :=
  (affineMatrixLpLift (affineFrameInverseTranspose F).symm.toContinuousLinearMap).comp
    ((schwartzDriftGradientStretch ρ).comp (affineFramePacketMetric F))

set_option maxHeartbeats 5000000 in
/-- The coefficient stretch is continuous along a continuous affine frame
    and Schwartz drift, with its signed metric work controlled by the
    pointwise Jacobian bound. -/
theorem affineMetricDriftGradientStretch_properties
    {J : Set ℝ} (F : ℝ → Space ≃L[ℝ] Space)
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) J)
    (hFinv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (hρ : ContinuousOn ρ J)
    {D : ℝ} (hD : 0 ≤ D)
    (hgrad : ∀ t ∈ J, ∀ i j : Fin 3, ∀ y, |(∂ₛ (e i) (ρ t j)) y| ≤ D) :
    ContinuousOn (fun t => affineMetricDriftGradientStretch (F t) (ρ t)) J ∧
    ∀ t ∈ J, ∀ u : Packet,
      -((9 * D) * ‖affineFramePacketMetric (F t) u‖ ^ 2) ≤
        ⟪affineFramePacketMetric (F t) u,
          affineFramePacketMetric (F t) (affineMetricDriftGradientStretch (F t) (ρ t) u)⟫_ℝ := by
  let G (t : ℝ) := affineFramePacketMetric (F t)
  let Gi (t : ℝ) := affineMatrixLpLift (affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap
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
  have hS : ContinuousOn S J := continuousOn_schwartzDriftGradientStretch ρ hρ
  have hinv (t : ℝ) (w : Packet) : G t (Gi t w) = w := by
    let A := affineFrameInverseTranspose (F t)
    change affineMatrixLpLift A.toContinuousLinearMap (affineMatrixLpLift A.symm.toContinuousLinearMap w) = w
    rw [← affineMatrixLpLift_comp_apply]
    have hA : A.toContinuousLinearMap.comp A.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ C³ := by
      apply ContinuousLinearMap.ext
      intro x
      exact A.apply_symm_apply x
    rw [hA]
    exact affinePointwiseOperatorFamily_id w
  refine ⟨hGi.clm_comp (hS.clm_comp hG), ?_⟩
  intro t ht u
  change -((9 * D) * ‖G t u‖ ^ 2) ≤ ⟪G t u, G t (Gi t (S t (G t u)))⟫_ℝ
  rw [hinv]
  have hnorm : ‖S t (G t u)‖ ≤ (9 * D) * ‖G t u‖ :=
    norm_schwartzDriftGradientStretch_le (ρ t) hD (hgrad t ht) (G t u)
  have hpair := abs_real_inner_le_norm (G t u) (S t (G t u))
  have hlow := neg_abs_le ⟪G t u, S t (G t u)⟫_ℝ
  have hmul := mul_le_mul_of_nonneg_left hnorm (norm_nonneg (G t u))
  nlinarith only [hpair, hlow, hmul]

end NavierStokes
