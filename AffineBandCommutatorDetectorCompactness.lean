import AffineBandDirectionalSupport
import AffineDriftCommutator

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private theorem detectorScalarTower : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- Multiplying bounded band-limited packets by a compact class of
    Schwartz coefficients with common compact support gives a relatively
    compact family in physical L². -/
theorem exists_compact_schwartzRealL2Multiplier_of_band
    {S K : Set V} (hS : IsCompact S) (hK : IsCompact K)
    {A : Set (𝓢(V, ℝ))} (hA : IsCompact A)
    (hsupport : ∀ a ∈ A, ∀ x ∉ S, a x = 0)
    {cap : ℝ} (hcap : 0 ≤ cap) :
    ∃ E : Set Packet, IsCompact E ∧
      ∀ a ∈ A, ∀ w ∈ packetFourierBand K, ‖w‖ ≤ cap →
        schwartzRealL2Multiplier a w ∈ E := by
  let W := {w : Packet | w ∈ packetFourierBand K ∧ ‖w‖ ≤ cap}
  let g (w : W) : Packet := 𝓕 w.1
  let B := closure (range fun w : W =>
    cutoffL2 hS.isClosed.measurableSet (𝓕⁻ (cutoffL2 hK.isClosed.measurableSet (g w))))
  have hB : IsCompact B :=
    isCompact_closure_spatialFourierCutoff hS hK g hcap fun w =>
      (Lp.norm_fourier_eq (w : Packet)).trans_le w.property.2
  let f (q : 𝓢(V, ℝ) × Packet) := schwartzRealL2Multiplier q.1 q.2
  have hcont : Continuous f :=
    (continuous_schwartzRealL2Multiplier continuous_fst).clm_apply continuous_snd
  refine ⟨f '' (A ×ˢ B), (hA.prod hB).image hcont, ?_⟩
  intro a ha w hw hnorm
  let c := cutoffL2 hS.isClosed.measurableSet w
  have hc : c ∈ B := by
    apply subset_closure
    refine ⟨(⟨w, hw, hnorm⟩ : W), ?_⟩
    change cutoffL2 hS.isClosed.measurableSet
      (𝓕⁻ (cutoffL2 hK.isClosed.measurableSet (𝓕 w : Packet))) = c
    rw [cutoffL2_eq_self_of_support hK.isClosed.measurableSet (𝓕 w : Packet) hw]
    have hinv : (𝓕⁻ (𝓕 w : Packet) : Packet) = w :=
      (Lp.fourierTransformₗᵢ V C³).symm_apply_apply w
    rw [hinv]
  refine ⟨(a, c), ⟨ha, hc⟩, ?_⟩
  change schwartzRealL2Multiplier a c = schwartzRealL2Multiplier a w
  apply Lp.ext
  filter_upwards [ae_cutoffL2_eq hS.isClosed.measurableSet w,
    coeFn_schwartzRealL2Multiplier a c, coeFn_schwartzRealL2Multiplier a w] with x hcut hc' hw'
  rw [hc', hw', show c x = _ from hcut]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
  · rw [hsupport a ha x hx]
    exact (zero_smul ℝ (S.indicator (w : V → C³) x)).trans (zero_smul ℝ (w x)).symm

private theorem continuous_cutoffDriftDivergence :
    Continuous (schwartzDriftDivergence : (Fin 3 → 𝓢(V, ℝ)) → 𝓢(V, ℝ)) := by
  unfold schwartzDriftDivergence
  apply continuous_finset_sum
  intro i _
  exact (LineDeriv.lineDerivOpCLM ℝ (𝓢(V, ℝ)) (EuclideanSpace.basisFun (Fin 3) ℝ i)).continuous.comp
    (continuous_apply i)

private theorem cutoffDriftDivergence_eq_zero_outside {S : Set V}
    (ρ : Fin 3 → 𝓢(V, ℝ)) (hρ : ∀ i, tsupport (ρ i : V → ℝ) ⊆ S) (x : V)
    (hx : x ∉ S) : schwartzDriftDivergence ρ x = 0 := by
  change (∑ i : Fin 3, LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i) (ρ i)) x = 0
  rw [SchwartzMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact image_eq_zero_of_notMem_tsupport
    (fun hn => hx (hρ i (SchwartzMap.tsupport_lineDerivOp_subset _ _ hn)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The exact transposed drift-commutator detectors belong to one compact
    set for a compact class of cutoff drifts and bounded annular tests. -/
theorem exists_compact_affineBand_commutator_detector
    {S K : Set V} (hS : IsCompact S) (hK : IsCompact K)
    {A : Set (Fin 3 → 𝓢(V, ℝ))} (hA : IsCompact A)
    (hsupport : ∀ ρ ∈ A, ∀ i, tsupport (ρ i : V → ℝ) ⊆ S)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ w ∈ packetFourierBand K, RepresentsFourierSobolev 1 w (C w))
    {cap : ℝ} (hcap : 0 ≤ cap) :
    ∃ E : Set Packet, IsCompact E ∧
      ∀ ρ ∈ A, ∀ w ∈ packetFourierBand K, ‖w‖ ≤ cap →
        physicalBesselSchwartzDrift 1 le_rfl ρ (C w) +
          schwartzRealL2Multiplier (schwartzDriftDivergence ρ) w ∈ E := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let D (i : Fin 3) : Packet →L[ℝ] Packet :=
    @physicalBesselDirectionalDerivative C³ _ _ _ detectorScalarTower 1 le_rfl (e i)
  let Ai (i : Fin 3) := (fun ρ : Fin 3 → 𝓢(V, ℝ) => ρ i) '' A
  let Ad := schwartzDriftDivergence '' A
  have hAi (i : Fin 3) : IsCompact (Ai i) := hA.image (continuous_apply i)
  have hAd : IsCompact Ad := hA.image continuous_cutoffDriftDivergence
  have hsi (i : Fin 3) : ∀ a ∈ Ai i, ∀ x ∉ S, a x = 0 := by
    rintro a ⟨ρ, hρ, rfl⟩ x hx
    exact image_eq_zero_of_notMem_tsupport (fun hn => hx (hsupport ρ hρ i hn))
  have hsd : ∀ a ∈ Ad, ∀ x ∉ S, a x = 0 := by
    rintro a ⟨ρ, hρ, rfl⟩ x hx
    exact cutoffDriftDivergence_eq_zero_outside ρ (hsupport ρ hρ) x hx
  have hi (i : Fin 3) := exists_compact_schwartzRealL2Multiplier_of_band hS hK
    (hAi i) (hsi i) (mul_nonneg (norm_nonneg (D i)) (mul_nonneg (norm_nonneg C) hcap))
  choose Ei hEi hcoveri using hi
  obtain ⟨Ed, hEd, hcoverd⟩ := exists_compact_schwartzRealL2Multiplier_of_band hS hK hAd hsd hcap
  let addTerms (q : (Fin 3 → Packet) × Packet) := (∑ i : Fin 3, q.1 i) + q.2
  have hcont : Continuous addTerms :=
    (continuous_finset_sum _ fun i _ => (continuous_apply i).comp continuous_fst).add continuous_snd
  let B : Set (Fin 3 → Packet) := {f | ∀ i, f i ∈ Ei i}
  have hB : IsCompact B := isCompact_pi_infinite hEi
  refine ⟨addTerms '' (B ×ˢ Ed), (hB.prod hEd).image hcont, ?_⟩
  intro ρ hρ w hw hwcap
  let q (i : Fin 3) := schwartzRealL2Multiplier (ρ i) (D i (C w))
  let qd := schwartzRealL2Multiplier (schwartzDriftDivergence ρ) w
  have hq (i : Fin 3) : q i ∈ Ei i := by
    apply hcoveri i (ρ i) ⟨ρ, hρ, rfl⟩
    · exact physicalBesselDirectionalDerivative_mem_packetFourierBand hK (e i) hw (hC w hw)
    · exact ((D i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((C.le_opNorm w).trans (mul_le_mul_of_nonneg_left hwcap (norm_nonneg C))) (norm_nonneg _))
  have hqd : qd ∈ Ed := hcoverd _ ⟨ρ, hρ, rfl⟩ w hw hwcap
  refine ⟨(q, qd), ⟨hq, hqd⟩, ?_⟩
  change (∑ i, q i) + qd = physicalBesselSchwartzDrift 1 le_rfl ρ (C w) + qd
  simp only [physicalBesselSchwartzDrift, schwartzRealL2Multiplier,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, q, D, e]

end NavierStokes
