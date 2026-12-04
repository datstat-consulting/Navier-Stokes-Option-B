import AffineBandlimitedRegularity
import HilbertMovingMetricSquare

open MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 3000000 in
/-- A compact band supplies a single Sobolev coordinate whose time-square
    bound follows from adjoint decay and metric equivalence. -/
theorem exists_annularSobolev_coordinate_metric_square
    {K : Set V} (hK : IsCompact K) (s : ℝ) {a b κ E : ℝ}
    (hab : a ≤ b) (hκ : 0 < κ) (hE : 0 ≤ E)
    (F : ℝ → Packet →L[ℝ] Packet) (z : ℝ → Packet)
    (hz : ContinuousOn z (Icc a b))
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K)
    (hcontrol : ∀ t ∈ Icc a b, ‖z t‖ ≤ E * ‖F t (z t)‖)
    (hdecay : ∀ t ∈ Icc a b,
      ‖F t (z t)‖ ≤ Real.exp (-κ * (b - t)) * ‖F b (z b)‖) :
    ∃ C ≥ (0 : ℝ), ∃ B : Packet →L[ℝ] Packet, ‖B‖ ≤ C ∧
      (∀ t ∈ Icc a b, RepresentsFourierSobolev s (z t) (B (z t))) ∧
      (∫ t in a..b, ‖B (z t)‖ ^ 2) ≤
        C ^ 2 * E ^ 2 * ‖F b (z b)‖ ^ 2 / (2 * κ) := by
  obtain ⟨C, hC, B, hB, hrep⟩ := exists_packetFourierBand_sobolevOperator hK s
  refine ⟨C, hC, B, hB, fun t ht => hrep _ (hband t ht), ?_⟩
  have hcoord (t : ℝ) (ht : t ∈ Icc a b) : ‖B (z t)‖ ≤ (C * E) * ‖F t (z t)‖ := by
    calc
      _ ≤ C * ‖z t‖ := (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
      _ ≤ C * (E * ‖F t (z t)‖) := mul_le_mul_of_nonneg_left (hcontrol t ht) hC
      _ = _ := by ring
  have h := integral_sq_norm_reweight_le_of_movingMetric_decay hab hκ (mul_nonneg hC hE)
    F B z hz hcoord hdecay
  simpa only [mul_pow] using h

end NavierStokes
