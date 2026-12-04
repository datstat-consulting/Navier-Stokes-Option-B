import AffineCompactClassCommutatorFirstCrossing
import PeriodicAffineCommutatorCompactClass

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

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
/-- One padded annulus and one charge threshold work for the physical
    drift commutator on the stated class of normalized windows. -/
theorem SolvesOn.exists_periodicAffine_commutator_firstCrossing
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    {K : Set V} (hK : IsCompact K) (hKzero : (0 : V) ∉ K)
    (M : ℝ) (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    {δ E cap energy horizon : ℝ} (hδ : 0 < δ)
    (hcap : 0 ≤ cap) (henergy : 0 ≤ energy) (hhorizon : 0 ≤ horizon) :
    ∃ (J : Set V) (low high threshold : ℝ), IsCompact J ∧ K ⊆ J ∧
      0 < low ∧ low ≤ high ∧ J ⊆ {ξ : V | low ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ high} ∧
      0 < threshold ∧
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∀ a b : ℝ, a < b → b - a ≤ horizon →
    ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) → ∀ origin : ℝ,
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space),
      MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T) →
      (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
        ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
    ∀ (U s w : ℝ → Packet),
      (∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t)) →
      (∀ t ∈ Icc a b, w t ∈ packetFourierBand K ∧ ‖w t‖ ≤ cap) →
    let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun x => u (x, physicalTime scale origin t))
    let comm (t : ℝ) := ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t)
      (s t - C (P (U t)))), w t⟫_ℝ
    ∀ {R B : ℝ}, 0 ≤ R → 0 ≤ B →
      (∀ t ∈ Icc a b, ∀ i x, |ρ t i x| ≤ R) →
      (∀ t ∈ Icc a b, ∀ x, |schwartzDriftDivergence (ρ t) x| ≤ B) →
    ContinuousOn comm (Icc a b) →
    (∀ t ∈ Icc a b, ‖U t - P (U t)‖ ≤ energy) →
    δ ≤ |∫ t in a..b, comm t| →
    ContinuousOn U (Icc a b) →
    ∀ frontier : ℝ, frontier ≤ threshold →
    (∀ ψ ∈ packetFourierBand (J ∩ Kᶜ), ‖ψ‖ = 1 → |⟪U a, ψ⟫_ℝ| < frontier) →
      ∃ t ∈ Ioo a b, ∃ ψ : Packet, ‖ψ‖ = 1 ∧ ψ ∈ packetFourierBand (J ∩ Kᶜ) ∧
        |⟪U t, ψ⟫_ℝ| = frontier ∧ ∀ q ∈ Ico a t, |⟪U q, ψ⟫_ℝ| < frontier := by
  obtain ⟨A, hA, hdet⟩ := hu.exists_compact_periodicAffine_commutator_detectors
    hν hK M χ hχ hc C hC (E := E) hcap
  obtain ⟨D₀, hD₀⟩ := hA.exists_bound_of_continuousOn continuous_id.continuousOn
  let D := max 1 D₀
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hDclass (d : Packet) (hd : d ∈ A) : ‖d‖ ≤ D := (hD₀ d hd).trans (le_max_right _ _)
  obtain ⟨J, low, high, hJ, hKJ, hlow, horder, hband, hselect⟩ :=
    exists_compactClass_commutator_annular_firstCrossing A hA K hK hKzero hδ henergy hD hhorizon hDclass
  let threshold := (δ / (horizon + 1) / 2) / (4 * D)
  have hthreshold : 0 < threshold := by
    dsimp only [threshold]
    positivity
  refine ⟨J, low, high, threshold, hJ, hKJ, hlow, horder, hband, hthreshold, ?_⟩
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P a b hab hlen scale hscale origin F center hclock hF U s w hs hw ρ comm R B hR hB hρ hdiv
    hcomm hU hcharge hUc frontier hfrontier hreset
  have hclass (t : ℝ) (ht : t ∈ Icc a b) :
      physicalBesselSchwartzDrift 1 le_rfl (ρ t) (C (w t)) +
        schwartzRealL2Multiplier (schwartzDriftDivergence (ρ t)) (w t) ∈ A :=
    hdet _ (hclock ht) scale hscale (F t) (hF t ht).1 (hF t ht).2 (center t) (w t) (hw t ht).1 (hw t ht).2
  exact hselect a b hab hlen hR hB C hC ρ U s w hρ hdiv hs (fun t ht => (hw t ht).1)
    hcomm hU hclass hcharge hUc frontier hfrontier hreset

end NavierStokes

