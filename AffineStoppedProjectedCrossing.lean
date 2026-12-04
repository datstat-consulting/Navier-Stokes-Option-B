import HilbertProjectedForcedCrossing
import AffineEuclideanLerayOrthogonal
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
/-- The bounded inverse affine frame converts metric decay into ambient
    packet decay, without changing the exponential rate. -/
theorem affineFrame_metricDecay_to_packetDecay
    {a b κ Emetric : ℝ} (hE : 0 ≤ Emetric)
    (F : ℝ → Space ≃L[ℝ] Space)
    (hframe : ∀ t ∈ Icc a b,
      ‖(affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap‖ ≤ Emetric)
    (z : ℝ → Packet) (φ : Packet)
    (hdecay : ∀ t ∈ Icc a b, ‖affineFramePacketMetric (F t) (z t)‖ ≤
      Real.exp (-κ * (b - t)) * ‖affineFramePacketMetric (F b) φ‖) :
    ∀ t ∈ Icc a b, ‖z t‖ ≤
      (1 + Emetric * ‖affineFramePacketMetric (F b) φ‖) * Real.exp (-κ * (b - t)) := by
  intro t ht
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
  have hnorm : ‖z t‖ ≤ Emetric * ‖affineFramePacketMetric (F t) (z t)‖ := by
    calc
      ‖z t‖ = ‖Gi (affineFramePacketMetric (F t) (z t))‖ := by rw [hinv]
      _ ≤ Emetric * ‖affineFramePacketMetric (F t) (z t)‖ := Gi.le_of_opNorm_le hGi _
  have hexp : 0 ≤ Real.exp (-κ * (b - t)) := (Real.exp_pos _).le
  have h := hnorm.trans (mul_le_mul_of_nonneg_left (hdecay t ht) hE)
  calc
    _ ≤ Emetric * (Real.exp (-κ * (b - t)) * ‖affineFramePacketMetric (F b) φ‖) := h
    _ ≤ (1 + Emetric * ‖affineFramePacketMetric (F b) φ‖) * Real.exp (-κ * (b - t)) := by
      nlinarith only [hexp]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 6000000 in
/-- The metric-decaying continuum adjoint has the paper's fixed-window
    crossing alternative for a strong compressed forward section. The
    projection residual is retained as an additional detecting term. -/
theorem affine_stopped_projected_fixedWindow_first_crossing
    {a b κ frontier cap Emetric : ℝ} {N : ℕ} (hab : a ≤ b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap) (hE : 0 ≤ Emetric)
    (F : ℝ → Space ≃L[ℝ] Space)
    (hframe : ∀ t ∈ Icc a b,
      ‖(affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap‖ ≤ Emetric)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b))
    (z : ℝ → Packet) (φ : Packet) (hterminal : z b = φ)
    (hφ : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) φ = φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hdecay : ∀ t ∈ Icc a b, ‖affineFramePacketMetric (F t) (z t)‖ ≤
      Real.exp (-κ * (b - t)) * ‖affineFramePacketMetric (F b) φ‖)
    (y f : ℝ → Packet) (R : Fin N → ℝ → Packet)
    (hf : ContinuousOn f (Icc a b)) (hR : ∀ j, ContinuousOn (R j) (Icc a b))
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y
      (-(affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)).comp
        ((A t).comp (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³))) (y t) +
          (f t + ∑ j, R j t)) (Icc a b) t)
    (hsize : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap) (hhit : frontier ≤ |⟪y b, φ⟫_ℝ|) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let residual (t : ℝ) := L ((A t).adjoint (z t - w t))
    let C := 1 + Emetric * ‖affineFramePacketMetric (F b) φ‖
    frontier / 2 ≤ |⟪y a, w a⟫_ℝ| ∨
      ∃ q ∈ Ioo a b, |⟪y q, w q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, w t⟫_ℝ|) ∧
        b - q ≤ Real.log (2 * (cap * C) / frontier) / κ ∧
        (frontier / 4 ≤ |∫ t in q..b, ⟪f t, w t⟫_ℝ| ∨
          (∃ j, frontier / (4 * (N + 1 : ℝ)) ≤ |∫ t in q..b, ⟪R j t, w t⟫_ℝ|) ∨
          frontier / (4 * (N + 1 : ℝ)) ≤ |∫ t in q..b, ⟪y t, residual t⟫_ℝ|) := by
  intro L w residual C
  have hC : 0 < C := by dsimp only [C]; positivity
  have hdecay' := affineFrame_metricDecay_to_packetDecay hE F hframe z φ hdecay
  have hhit' : frontier ≤ |⟪y b, L (z b)⟫_ℝ| := by rw [hterminal, hφ]; exact hhit
  exact projected_adjoint_fixedWindow_first_crossing hab hκ hfrontier hcap hC L
    affineEuclideanLeray_selfAdjoint
    (affinePhysicalLeray_idempotent (ContinuousLinearEquiv.refl ℂ C³))
    norm_affineEuclideanLeray_le_one A hA z hz hdecay' y f R hf hR hy hsize hhit'

end NavierStokes
