import AffineAnnularMetricSquare
import AffineFrameAdjointDecay

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 4000000 in
/-- A continuum annular adjoint with metric decay has a half-order
    Fourier-Sobolev coordinate with the corresponding square bound. -/
theorem exists_affineAnnular_halfSobolev_square
    {K : Set V} (hK : IsCompact K) {a b κ E : ℝ}
    (hab : a ≤ b) (hκ : 0 < κ) (hE : 0 ≤ E)
    (F : ℝ → Space ≃L[ℝ] Space) (z : ℝ → Packet) (φ : Packet)
    (hzterm : z b = φ) (hz : ContinuousOn z (Icc a b))
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K)
    (hframe : ∀ t ∈ Icc a b,
      ‖(affineFrameInverseTranspose (F t)).symm.toContinuousLinearMap‖ ≤ E)
    (hdecay : ∀ t ∈ Icc a b,
      ‖affineFramePacketMetric (F t) (z t)‖ ≤
        Real.exp (-κ * (b - t)) * ‖affineFramePacketMetric (F b) φ‖) :
    ∃ C ≥ (0 : ℝ), ∃ B : Packet →L[ℝ] Packet, ‖B‖ ≤ C ∧
      (∀ t ∈ Icc a b, RepresentsFourierSobolev (1 / 2) (z t) (B (z t))) ∧
      (∫ t in a..b, ‖B (z t)‖ ^ 2) ≤
        C ^ 2 * E ^ 2 * ‖affineFramePacketMetric (F b) φ‖ ^ 2 / (2 * κ) := by
  let G (t : ℝ) := affineFramePacketMetric (F t)
  have hcontrol (t : ℝ) (ht : t ∈ Icc a b) : ‖z t‖ ≤ E * ‖G t (z t)‖ := by
    have h := (affineMatrix_metric_norm_equivalence (affineFrameInverseTranspose (F t)) (z t)).2
    exact h.trans (mul_le_mul_of_nonneg_right (hframe t ht) (norm_nonneg _))
  have hdecay' (t : ℝ) (ht : t ∈ Icc a b) :
      ‖G t (z t)‖ ≤ Real.exp (-κ * (b - t)) * ‖G b (z b)‖ := by
    simpa only [G, hzterm] using hdecay t ht
  obtain ⟨C, hC, B, hB, hrep, hsquare⟩ :=
    exists_annularSobolev_coordinate_metric_square hK (1 / 2) hab hκ hE G z hz hband hcontrol hdecay'
  exact ⟨C, hC, B, hB, hrep, by simpa only [G, hzterm] using hsquare⟩

end NavierStokes
