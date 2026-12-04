import AffineFrameAdjointDecay

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 4000000 in
/-- The low-strain frontier and frame equivalence convert a physical
    quadratic work estimate into the metric work bound used by the
    stopped annular generator. -/
theorem affineMetric_work_bound_of_lowStrain
    {K : Set V} {J : Set ℝ} {C η E loss : ℝ}
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hE : 0 ≤ E)
    (F : ℝ → Space ≃L[ℝ] Space) (R : ℝ → Packet →L[ℝ] Packet) (strain : ℝ → ℝ)
    (hstrain : ∀ t ∈ J, |strain t| ≤ η)
    (hframe : ∀ t ∈ J, ‖(affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap‖ ≤ E)
    (hwork : ∀ t ∈ J, ∀ u ∈ packetFourierBand K,
      -(C * (strain t) ^ 2 * ‖u‖ ^ 2) ≤
        ⟪affineFramePacketMetric (F t) u, affineFramePacketMetric (F t) (R t u)⟫_ℝ)
    (hbudget : C * η ^ 2 * E ^ 2 ≤ loss) :
    ∀ t ∈ J, ∀ u ∈ packetFourierBand K,
      -(loss * ‖affineFramePacketMetric (F t) u‖ ^ 2) ≤
        ⟪affineFramePacketMetric (F t) u, affineFramePacketMetric (F t) (R t u)⟫_ℝ := by
  intro t ht u hu
  let G := affineFramePacketMetric (F t)
  have hs : (strain t) ^ 2 ≤ η ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (strain t)) (hstrain t ht) 2
    simpa only [sq_abs] using h
  have hstrain' : C * (strain t) ^ 2 ≤ C * η ^ 2 := mul_le_mul_of_nonneg_left hs hC
  have hmetric : ‖u‖ ≤ E * ‖G u‖ := by
    have h := (affineMatrix_metric_norm_equivalence (affineFrameInverseTranspose (F t)) u).2
    exact h.trans (mul_le_mul_of_nonneg_right (hframe t ht) (norm_nonneg _))
  have hnorm : ‖u‖ ^ 2 ≤ E ^ 2 * ‖G u‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg u) hmetric 2
  have hcost : C * (strain t) ^ 2 * ‖u‖ ^ 2 ≤ loss * ‖G u‖ ^ 2 := by
    calc
      _ ≤ (C * η ^ 2) * (E ^ 2 * ‖G u‖ ^ 2) :=
        mul_le_mul hstrain' hnorm (sq_nonneg _) (mul_nonneg hC (sq_nonneg η))
      _ = (C * η ^ 2 * E ^ 2) * ‖G u‖ ^ 2 := by ring
      _ ≤ loss * ‖G u‖ ^ 2 := mul_le_mul_of_nonneg_right hbudget (sq_nonneg _)
  exact (neg_le_neg hcost).trans (hwork t ht u hu)

end NavierStokes
