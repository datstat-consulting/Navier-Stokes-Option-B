import AffineProjectedAdjointResidualBound
import AffineFrameAdjointDecay

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- The stopped affine metric decay supplies the packet bound needed for
    the projected-adjoint residual estimate. The operator bound is kept
    explicit so that its dependence on the stopping parameters is visible. -/
theorem affine_stoppedAdjoint_projected_residual_shortWindow
    {a b κ Emetric C U : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    (hE : 0 ≤ Emetric) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (F : ℝ → Space ≃L[ℝ] Space)
    (hframe : ∀ t ∈ Icc a b,
      ‖(affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap‖ ≤ Emetric)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b))
    (hAbound : ∀ t ∈ Icc a b, ‖A t‖ ≤ C)
    (z : ℝ → Packet) (φ : Packet) (hterminal : z b = φ)
    (hφ : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) φ = φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hdecay : ∀ t ∈ Icc a b, ‖affineFramePacketMetric (F t) (z t)‖ ≤
      Real.exp (-κ * (b - t)) * ‖affineFramePacketMetric (F b) φ‖)
    (y : ℝ → Packet) (hybound : ∀ t ∈ Icc a b, ‖y t‖ ≤ U) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let residual (t : ℝ) := L ((A t).adjoint (z t - L (z t)))
    let M := Emetric * ‖affineFramePacketMetric (F b) φ‖
    (∀ t ∈ Icc a b, ‖z t‖ ≤ M) ∧
    (∀ t ∈ Icc a b, ‖residual t‖ ≤ 2 * C ^ 2 * M * (b - t)) ∧
    ∀ q ∈ Icc a b,
      |∫ t in q..b, ⟪y t, residual t⟫_ℝ| ≤ 2 * U * C ^ 2 * M * (b - q) ^ 2 := by
  intro L residual M
  have hM : 0 ≤ M := mul_nonneg hE (norm_nonneg _)
  have hnorm (t : ℝ) (ht : t ∈ Icc a b) : ‖z t‖ ≤ M := by
    let D := affineFrameInverseTranspose (F t)
    let Gi := affineMatrixLpLift D.symm.toContinuousLinearMap
    have hinv (v : Packet) : Gi (affineFramePacketMetric (F t) v) = v := by
      change affineMatrixLpLift D.symm.toContinuousLinearMap
        (affineMatrixLpLift D.toContinuousLinearMap v) = v
      rw [← affineMatrixLpLift_comp_apply]
      have hD : D.symm.toContinuousLinearMap.comp D.toContinuousLinearMap =
          ContinuousLinearMap.id ℂ C³ := by
        apply ContinuousLinearMap.ext
        intro x
        exact D.symm_apply_apply x
      rw [hD]
      exact affinePointwiseOperatorFamily_id v
    have hGi : ‖Gi‖ ≤ Emetric := by
      change ‖(D.symm.toContinuousLinearMap.compLpL 2 (volume : Measure V)).restrictScalars ℝ‖ ≤ Emetric
      rw [ContinuousLinearMap.norm_restrictScalars]
      exact D.symm.toContinuousLinearMap.norm_compLpL_le.trans (hframe t ht)
    have hexp : Real.exp (-κ * (b - t)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (sub_nonneg.mpr ht.2)
    have hmetric : ‖affineFramePacketMetric (F t) (z t)‖ ≤
        ‖affineFramePacketMetric (F b) φ‖ :=
      (hdecay t ht).trans (by nlinarith [norm_nonneg (affineFramePacketMetric (F b) φ)])
    calc
      ‖z t‖ = ‖Gi (affineFramePacketMetric (F t) (z t))‖ := by rw [hinv]
      _ ≤ Emetric * ‖affineFramePacketMetric (F t) (z t)‖ := Gi.le_of_opNorm_le hGi _
      _ ≤ M := mul_le_mul_of_nonneg_left hmetric hE
  have hfixed : L (z b) = z b := by rw [hterminal]; exact hφ
  obtain ⟨_hdefect, hres, hwork⟩ :=
    affine_projectedAdjoint_residual_shortWindow hab hC hM hU A hA z hz hfixed hAbound hnorm y hybound
  exact ⟨hnorm, hres, hwork⟩

end NavierStokes
