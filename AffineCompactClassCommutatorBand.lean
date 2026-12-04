import FourierCompactClassWindow
import AffineBandCommutatorDetector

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
set_option maxHeartbeats 10000000 in
/-- A compact class of transposed drift detectors fixes one padded band
    before any individual commutator test and normalized window. -/
theorem exists_compactClass_commutator_paddedBand
    (A : Set Packet) (hA : IsCompact A) (K : Set V) (hK : IsCompact K)
    (hKzero : (0 : V) ∉ K)
    {δ E D H : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E) (hD : 0 < D) (hH : 0 ≤ H)
    (hDclass : ∀ d ∈ A, ‖d‖ ≤ D) :
    ∃ J : Set V, IsCompact J ∧ K ⊆ J ∧ (0 : V) ∉ J ∧
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∀ a b : ℝ, a < b → b - a ≤ H →
    ∀ {M B : ℝ}, 0 ≤ M → 0 ≤ B →
    ∀ (C : Packet →L[ℝ] Packet),
      (∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) →
    ∀ (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (U s w : ℝ → Packet),
      (∀ t ∈ Icc a b, ∀ i x, |ρ t i x| ≤ M) →
      (∀ t ∈ Icc a b, ∀ x, |schwartzDriftDivergence (ρ t) x| ≤ B) →
      (∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t)) →
      (∀ t ∈ Icc a b, w t ∈ packetFourierBand K) →
    let detector (t : ℝ) := physicalBesselSchwartzDrift 1 le_rfl (ρ t) (C (w t)) +
      schwartzRealL2Multiplier (schwartzDriftDivergence (ρ t)) (w t)
    let comm (t : ℝ) := ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t)
      (s t - C (P (U t)))), w t⟫_ℝ
    ContinuousOn comm (Icc a b) →
    (∀ t ∈ Icc a b, ‖U t - P (U t)‖ ≤ E) →
    (∀ t ∈ Icc a b, detector t ∈ A) →
    δ ≤ |∫ t in a..b, comm t| →
      ∃ t ∈ Ioo a b, ∃ ψ : Packet, ‖ψ‖ = 1 ∧
        ψ ∈ packetFourierBand (J ∩ Kᶜ) ∧
        (δ / (H + 1) / 2) / (4 * D) ≤ |⟪U t, ψ⟫_ℝ| := by
  obtain ⟨J, hJ, hKJ, hJzero, hselect⟩ := exists_compactClass_paddedBand_work_packet A hA K hK hKzero
    hδ hE hD hH hDclass
  refine ⟨J, hJ, hKJ, hJzero, ?_⟩
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P a b hab hlen M B hM hB C hC ρ U s w hρ hdiv hs hw detector comm hcomm hU hdet hcharge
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
  exact hselect a b hab hlen U detector hwork hU hdet hworkcharge

end NavierStokes
