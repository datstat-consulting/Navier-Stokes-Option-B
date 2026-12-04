import FourierPaddedDetectorPacket
import ContinuousInteriorDefect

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- Uniform padded-band approximation of an off-band detector converts
    its charged work to a unit packet at a strictly interior time. -/
theorem offBand_work_forces_interior_padded_packet
    {K J : Set V} (hK : IsCompact K) (hJ : MeasurableSet J) (hKJ : K ⊆ J)
    {a b δ E D ε : ℝ} (hab : a < b) (hδ : 0 < δ) (hE : 0 ≤ E)
    (hD : 0 < D) (U d : ℝ → Packet) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let work (t : ℝ) := ⟪U t - P (U t), d t⟫_ℝ
    ContinuousOn work (Icc a b) →
    (∀ t ∈ Icc a b, ‖U t - P (U t)‖ ≤ E) →
    (∀ t ∈ Icc a b, ∃ d₀ : Packet, d₀ ∈ packetFourierBand J ∧
      ‖d₀‖ ≤ D ∧ ‖d t - d₀‖ ≤ ε) →
    E * ε ≤ (δ / (b - a) / 2) / 2 →
    δ ≤ |∫ t in a..b, work t| →
      ∃ t ∈ Ioo a b, ∃ ψ : Packet, ‖ψ‖ = 1 ∧
        ψ ∈ packetFourierBand (J ∩ Kᶜ) ∧
        (δ / (b - a) / 2) / (4 * D) ≤ |⟪U t, ψ⟫_ℝ| := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P work hwork hU happ hsmall hcharge
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : |work t| ≤ (1 : ℝ) * ‖work t‖ := by
    simp only [one_mul, Real.norm_eq_abs, le_refl]
  obtain ⟨t, ht, htcharge⟩ := continuous_boundedWork_forces_interior_state_norm
    hab hδ zero_lt_one work work hwork hwork hpoint hcharge
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨d₀, hd₀, hdnorm, happrox⟩ := happ t ht'
  have htime : 0 < b - a := sub_pos.mpr hab
  have hη : 0 < δ / (b - a) / 2 := by positivity
  have hworkcharge : δ / (b - a) / 2 ≤ |⟪U t - P (U t), d t⟫_ℝ| := by
    simpa only [one_mul, Real.norm_eq_abs] using htcharge.le
  obtain ⟨ψ, hψnorm, hψband, hψcharge⟩ :=
    exists_boundedBand_offBand_charged_packet hK hJ hKJ (U t) (d t) d₀ hη hE hD
      hd₀ hdnorm happrox (hU t ht') hsmall hworkcharge
  exact ⟨t, ht, ψ, hψnorm, hψband, hψcharge⟩

end NavierStokes
