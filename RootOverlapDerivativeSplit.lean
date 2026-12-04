import RootCollarOverlapDerivative
import AffineBesselDirection

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Phase" => V × V
local notation "Packet" => AffinePacketVectorL2

private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 1400000 in
/-- The exact overlap derivative accepts a four-thirds budget on its input
    contribution and a separate square-integrable activation phase budget. -/
theorem exists_rootOverlapDerivative_time_bound_of_input_fourThirds
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b)
    (hinterval : ∀ᵐ t ∂μ, t ∈ Icc a b) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    {ι : Type*} (k : ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j))
    (hp₁ : ∀ j ξ, |p j ξ| ≤ 1) (hfloor : ∀ ξ, ‖ξ‖ < r → p k ξ = 0)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (o : ℝ → ι → Phase → ℝ) (ho : ∀ t j, Measurable (o t j))
    (ho₁ : ∀ t j z, |o t j z| ≤ 1) (ho₀ : ∀ t j z, 0 ≤ o t j z)
    (β : ℝ → Phase → ℝ) (hβ : ∀ t, Measurable (β t))
    (K : ℝ → ℝ) (hK : ∀ t, 0 < K t) (hβ₁ : ∀ t η, |β t η| ≤ K t)
    (u v D : ℝ → Packet) :
    let L (t : ℝ) := finiteRootVelocity {k} p hp hp₁ ψ hψ (o t) (ho t) (ho₁ t) (v t)
    let A (t : ℝ) := rootShellActivation (p k) (hp k) (hp₁ k) (ψ k) (hψ k)
      (β t) (hβ t) (hK t) (hβ₁ t) (u t)
    let Mu (t : ℝ) := ∫ η, |β t η| ^ 2 *
      ‖rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (u t) η‖ ^ 2 ∂phaseVolume
    let B (t : ℝ) := negativeBesselSnapshot s hs (L t)
    AEStronglyMeasurable L μ → Integrable Mu μ →
    (∀ᵐ t ∂μ, HasDerivAt D (-(L t + A t)) t) →
    ∀ hB : MemLp B (4 / 3) μ,
      let T (t : ℝ) := negativeBesselSnapshot s hs (derivWithin D (Icc a b) t)
      ∃ hT : MemLp T (4 / 3) μ,
        ‖hT.toLp T‖ ≤ ‖hB.toLp B‖ + (1 + r ^ 2) ^ (-s / 2) *
          Real.sqrt (2 * ∫ t, Mu t ∂μ) * (μ Set.univ).toReal ^ (1 / 4 : ℝ) := by
  intro L A Mu B hL hMu hExact hB T
  have hdEq : ∀ᵐ t ∂μ, derivWithin D (Icc a b) t = -(L t + A t) := by
    filter_upwards [hinterval, hExact] with t ht hd
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
  have hdMeas : AEStronglyMeasurable (derivWithin D (Icc a b)) μ :=
    (stronglyMeasurable_packet_derivWithin_Icc D hab).aestronglyMeasurable
  have hAeq : (fun t => derivWithin D (Icc a b) t + L t) =ᵐ[μ] (fun t => -A t) := by
    filter_upwards [hdEq] with t ht
    change derivWithin D (Icc a b) t + L t = -A t
    rw [ht]
    abel
  have hAmeas : AEStronglyMeasurable (fun t => -A t) μ := (hdMeas.add hL).congr hAeq
  have hZeroL (t : ℝ) : finiteRootVelocity {k} p hp hp₁ ψ hψ (o t) (ho t) (ho₁ t) (0 : Packet) = 0 := by
    have hzero : WithLp.toLp 2 (fun _ : Fin 3 => (0 : Lp ℂ 2 (volume : Measure V))) = 0 := rfl
    simp only [finiteRootVelocity, finiteRootChannel, map_zero, PiLp.zero_apply, Finset.sum_singleton, hzero]
  have hZeroAnalysis : rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (0 : Packet) = 0 := by
    have hzero : WithLp.toLp 2 (fun _ : Fin 3 => (0 : Lp ℂ 2 phaseVolume)) = 0 := rfl
    simp only [rootVelocityPacketAnalysis, map_zero, PiLp.zero_apply, hzero]
  have hZeroMassPoint (t : ℝ) : (∫ η, o t k η *
      ‖rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (0 : Packet) η‖ ^ 2 ∂phaseVolume) = 0 := by
    have hm : (fun η : Phase => o t k η * ‖(0 : Lp C³ 2 phaseVolume) η‖ ^ 2) =ᵐ[phaseVolume] fun _ => 0 := by
      filter_upwards [Lp.coeFn_zero (μ := phaseVolume) (p := 2) (E := C³)] with η hη
      change o t k η * ‖(0 : Lp C³ 2 phaseVolume) η‖ ^ 2 = 0
      simp only [hη, Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    simpa only [hZeroAnalysis, integral_zero] using integral_congr_ae hm
  have hZeroMass : Integrable (fun t : ℝ => ∫ η, o t k η *
      ‖rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (0 : Packet) η‖ ^ 2 ∂phaseVolume) μ := by
    simpa only [hZeroMassPoint] using integrable_zero ℝ ℝ μ
  let R (t : ℝ) := negativeBesselSnapshot s hs (-A t)
  have hAct : ∃ hR : MemLp R (4 / 3) μ,
      ‖hR.toLp R‖ ≤ (1 + r ^ 2) ^ (-s / 2) * Real.sqrt (2 * ∫ t, Mu t ∂μ) *
        (μ Set.univ).toReal ^ (1 / 4 : ℝ) := by
    have hm : AEStronglyMeasurable (fun t => -(finiteRootVelocity {k} p hp hp₁ ψ hψ
      (o t) (ho t) (ho₁ t) (0 : Packet) + A t)) μ := by
      simpa only [hZeroL, zero_add] using hAmeas
    obtain ⟨hR, hbound⟩ := exists_rootOverlapDerivative_time_bound hs hr k p hp hp₁ hfloor ψ hψ
      o ho ho₁ ho₀ β hβ K hK hβ₁ u (fun _ => 0) hm hZeroMass hMu
    have hR' : MemLp R (4 / 3) μ := by simpa only [R, hZeroL, zero_add] using hR
    exact ⟨hR', by simpa only [Lp.norm_toLp, R, hZeroL, zero_add, hZeroMassPoint] using hbound⟩
  obtain ⟨hR, hRBound⟩ := hAct
  let Q : Packet →L[ℝ] Packet :=
    @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) s hs
  have hTeq : T =ᵐ[μ] (-B) + R := by
    filter_upwards [hdEq] with t ht
    change Q (derivWithin D (Icc a b) t) = -Q (L t) + Q (-A t)
    rw [ht]
    simp only [map_neg, map_add]
    abel
  let hSum := hB.neg.add hR
  have hT : MemLp T (4 / 3) μ := hSum.ae_eq hTeq.symm
  have hT' : hT.toLp T = hSum.toLp ((-B) + R) :=
    Lp.ext ((hT.coeFn_toLp.trans hTeq).trans hSum.coeFn_toLp.symm)
  refine ⟨hT, ?_⟩
  rw [hT', MemLp.toLp_add hB.neg hR, MemLp.toLp_neg hB]
  calc
    _ ≤ ‖-(hB.toLp B)‖ + ‖hR.toLp R‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_neg]; exact add_le_add le_rfl hRBound

end NavierStokes
