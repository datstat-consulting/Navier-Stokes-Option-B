import AffineBandCommutatorDetector
import ContinuousInteriorDefect

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- Charged order-one commutator work forces a quantitative off-band
    velocity defect at a strictly interior time. -/
theorem affineBand_commutator_work_forces_interior_offBand
    {K : Set V} (hK : IsCompact K) {a b δ M B W : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (U s w : ℝ → Packet)
    (hU : ContinuousOn U (Icc a b))
    (hρ : ∀ t ∈ Icc a b, ∀ i x, |ρ t i x| ≤ M)
    (hdiv : ∀ t ∈ Icc a b, ∀ x, |schwartzDriftDivergence (ρ t) x| ≤ B)
    (hs : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t))
    (hw : ∀ t ∈ Icc a b, w t ∈ packetFourierBand K)
    (hwbound : ∀ t ∈ Icc a b, ‖w t‖ ≤ W) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let comm (t : ℝ) := ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t)
      (s t - C (P (U t)))), w t⟫_ℝ
    let Z := 1 + (((9 * (2 * Real.pi) * M) * ‖C‖ + B) * W)
    ContinuousOn comm (Icc a b) → δ ≤ |∫ t in a..b, comm t| →
      ∃ t ∈ Ioo a b, (δ / (Z * (b - a))) / 2 < ‖U t - P (U t)‖ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P comm Z hcomm hcharge
  have hcoeff : 0 ≤ (9 * (2 * Real.pi) * M) * ‖C‖ + B := by positivity
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  have hoff : ContinuousOn (fun t => U t - P (U t)) (Icc a b) :=
    hU.sub (P.continuous.comp_continuousOn hU)
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : |comm t| ≤ Z * ‖U t - P (U t)‖ := by
    have hbase := affineBand_commutator_le_offBand hK C hC (ρ t) hM hB
      (hρ t ht) (hdiv t ht) (U t) (s t) (w t) (hs t ht) (hw t ht)
    have hW' : ((9 * (2 * Real.pi) * M) * ‖C‖ + B) * ‖w t‖ ≤ Z := by
      dsimp only [Z]
      have h := mul_le_mul_of_nonneg_left (hwbound t ht) hcoeff
      linarith
    exact hbase.trans (mul_le_mul_of_nonneg_right hW' (norm_nonneg _))
  exact continuous_boundedWork_forces_interior_state_norm hab hδ hZ (fun t => U t - P (U t)) comm
    hoff hcomm hpoint hcharge

end NavierStokes
