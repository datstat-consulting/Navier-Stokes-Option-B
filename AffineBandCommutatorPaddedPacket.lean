import AffineBandCommutatorDetector
import FourierPaddedWindowWork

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
set_option maxHeartbeats 9000000 in
/-- Charged drift-commutator work yields an earlier packet in a fixed
    padded Fourier band when its transposed detectors admit a uniform
    approximation in that band. -/
theorem affineBand_commutator_work_forces_interior_padded_packet
    {K J : Set V} (hK : IsCompact K) (hJ : MeasurableSet J) (hKJ : K ⊆ J)
    {a b δ E D ε M B : ℝ} (hab : a < b) (hδ : 0 < δ) (hE : 0 ≤ E)
    (hD : 0 < D) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (U s w : ℝ → Packet)
    (hρ : ∀ t ∈ Icc a b, ∀ i x, |ρ t i x| ≤ M)
    (hdiv : ∀ t ∈ Icc a b, ∀ x, |schwartzDriftDivergence (ρ t) x| ≤ B)
    (hs : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t))
    (hw : ∀ t ∈ Icc a b, w t ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let detector (t : ℝ) := physicalBesselSchwartzDrift 1 le_rfl (ρ t) (C (w t)) +
      schwartzRealL2Multiplier (schwartzDriftDivergence (ρ t)) (w t)
    let comm (t : ℝ) := ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t)
      (s t - C (P (U t)))), w t⟫_ℝ
    ContinuousOn comm (Icc a b) →
    (∀ t ∈ Icc a b, ‖U t - P (U t)‖ ≤ E) →
    (∀ t ∈ Icc a b, ∃ d₀ : Packet, d₀ ∈ packetFourierBand J ∧
      ‖d₀‖ ≤ D ∧ ‖detector t - d₀‖ ≤ ε) →
    E * ε ≤ (δ / (b - a) / 2) / 2 →
    δ ≤ |∫ t in a..b, comm t| →
      ∃ t ∈ Ioo a b, ∃ ψ : Packet, ‖ψ‖ = 1 ∧
        ψ ∈ packetFourierBand (J ∩ Kᶜ) ∧
        (δ / (b - a) / 2) / (4 * D) ≤ |⟪U t, ψ⟫_ℝ| := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P detector comm hcomm hU happ hsmall hcharge
  let work (t : ℝ) := ⟪U t - P (U t), detector t⟫_ℝ
  have heq (t : ℝ) (ht : t ∈ Icc a b) : comm t = -work t :=
    affineBand_commutator_eq_offBandDetector hK C hC (ρ t) hM hB (hρ t ht) (hdiv t ht)
      (U t) (s t) (w t) (hs t ht) (hw t ht)
  have hwork : ContinuousOn work (Icc a b) := by
    apply hcomm.neg.congr
    intro t ht
    change work t = -comm t
    rw [heq t ht, neg_neg]
  have hint : (∫ t in a..b, comm t) = -(∫ t in a..b, work t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    exact heq t (by simpa only [uIcc_of_le hab.le] using ht)
  have hworkcharge : δ ≤ |∫ t in a..b, work t| := by
    simpa only [hint, abs_neg] using hcharge
  exact offBand_work_forces_interior_padded_packet hK hJ hKJ hab hδ hE hD U detector
    hwork hU happ hsmall hworkcharge

end NavierStokes
