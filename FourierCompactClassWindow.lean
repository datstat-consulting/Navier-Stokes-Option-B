import FourierCompactDetectorEnvelope
import FourierPaddedWindowWork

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
set_option maxHeartbeats 10000000 in
/-- A compact detector class fixes a common padded Fourier band before
    the choice of test or window, on every window of a fixed maximum length. -/
theorem exists_compactClass_paddedBand_work_packet
    (A : Set Packet) (hA : IsCompact A) (K : Set V) (hK : IsCompact K)
    (hKzero : (0 : V) ∉ K)
    {δ E D H : ℝ} (hδ : 0 < δ) (hE : 0 ≤ E) (hD : 0 < D) (hH : 0 ≤ H)
    (hDclass : ∀ d ∈ A, ‖d‖ ≤ D) :
    ∃ J : Set V, IsCompact J ∧ K ⊆ J ∧ (0 : V) ∉ J ∧
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∀ a b : ℝ, a < b → b - a ≤ H → ∀ U d : ℝ → Packet,
      ContinuousOn (fun t => ⟪U t - P (U t), d t⟫_ℝ) (Icc a b) →
      (∀ t ∈ Icc a b, ‖U t - P (U t)‖ ≤ E) →
      (∀ t ∈ Icc a b, d t ∈ A) →
      δ ≤ |∫ t in a..b, ⟪U t - P (U t), d t⟫_ℝ| →
      ∃ t ∈ Ioo a b, ∃ ψ : Packet, ‖ψ‖ = 1 ∧
        ψ ∈ packetFourierBand (J ∩ Kᶜ) ∧
        (δ / (H + 1) / 2) / (4 * D) ≤ |⟪U t, ψ⟫_ℝ| := by
  let ε := δ / (4 * (H + 1) * (E + 1))
  have hHpos : 0 < H + 1 := by linarith
  have hEpos : 0 < E + 1 := by linarith
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨J, hJ, hKJ, hJzero, happ⟩ := exists_compact_paddedBand_approximants A hA K hK hKzero hε
  refine ⟨J, hJ, hKJ, hJzero, ?_⟩
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P a b hab hlen U d hwork hU hd hcharge
  have htime : 0 < b - a := sub_pos.mpr hab
  have hfirst : E * ε ≤ δ / (4 * (H + 1)) := calc
    E * ε ≤ (E + 1) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
    _ = δ / (4 * (H + 1)) := by
      dsimp only [ε]
      field_simp [hHpos.ne', hEpos.ne']
  have hsecond : δ / (4 * (H + 1)) ≤ δ / (4 * (b - a)) :=
    div_le_div_of_nonneg_left hδ.le (by positivity) (by nlinarith)
  have hsmall : E * ε ≤ (δ / (b - a) / 2) / 2 := calc
    E * ε ≤ δ / (4 * (b - a)) := hfirst.trans hsecond
    _ = (δ / (b - a) / 2) / 2 := by
      rw [div_div, div_div]
      congr 1
      ring
  have happ' (t : ℝ) (ht : t ∈ Icc a b) : ∃ d₀ : Packet, d₀ ∈ packetFourierBand J ∧
      ‖d₀‖ ≤ D ∧ ‖d t - d₀‖ ≤ ε := by
    obtain ⟨d₀, hband, hnorm, herr⟩ := happ (d t) (hd t ht)
    exact ⟨d₀, hband, hnorm.trans (hDclass (d t) (hd t ht)), herr.le⟩
  obtain ⟨t, ht, ψ, hψ, hψband, hψcharge⟩ :=
    offBand_work_forces_interior_padded_packet hK hJ.isClosed.measurableSet hKJ
      hab hδ hE hD U d hwork hU happ' hsmall hcharge
  have hratio : δ / (H + 1) ≤ δ / (b - a) :=
    div_le_div_of_nonneg_left hδ.le htime (by linarith)
  have huniform : (δ / (H + 1) / 2) / (4 * D) ≤
      (δ / (b - a) / 2) / (4 * D) := by gcongr
  exact ⟨t, ht, ψ, hψ, hψband, huniform.trans hψcharge⟩

end NavierStokes
