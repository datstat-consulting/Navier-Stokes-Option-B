import AffineBandlimitedEnvelope
import AffineLowFourierHessian

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- Every packet in a bounded Fourier band has a smooth representative. -/
theorem packetFourierBand_exists_smoothRepresentative {K : Set V} {r : ℝ}
    (hr : 0 ≤ r) (hK : K ⊆ Metric.closedBall (0 : V) r) {u : Packet}
    (hu : u ∈ packetFourierBand K) :
    ∃ f : V → C³, ContDiff ℝ ∞ f ∧ f =ᵐ[vol] (u : V → C³) := by
  have hball : ∀ᵐ ξ ∂vol, ξ ∉ Metric.closedBall (0 : V) r → (𝓕 u : Packet) ξ = 0 := by
    filter_upwards [hu] with ξ hξ hout
    exact hξ (fun hmem => hout (hK hmem))
  have hsupp : ∀ᵐ ξ ∂vol, r < ‖ξ‖ → (𝓕 u : Packet) ξ = 0 := by
    filter_upwards [hball] with ξ hξ hlarge
    apply hξ
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hlarge
  have hint : Integrable ((𝓕 u : Packet) : V → C³) :=
    integrable_of_compact_spectrum (isCompact_closedBall (0 : V) r) (𝓕 u) hball
  have hsmooth := (smooth_and_norm_fderiv_fderiv_inverseFourier_le_of_spectral_ball_l2
    (Lp.memLp (𝓕 u : Packet)) hr hsupp).1
  have heq := ae_inverseFourierLp_eq_integral_of_integrable (𝓕 u : Packet) hint
  have hinv : (𝓕⁻ (𝓕 u) : Packet) = u := (Lp.fourierTransformₗᵢ V C³).symm_apply_apply u
  rw [hinv] at heq
  exact ⟨𝓕⁻ (((𝓕 u : Packet) : V → C³)), hsmooth, heq.symm⟩

/-- Compact Fourier support supplies the bounded ball required for a
    smooth representative. -/
theorem packetFourierBand_compact_exists_smoothRepresentative {K : Set V}
    (hK : IsCompact K) {u : Packet} (hu : u ∈ packetFourierBand K) :
    ∃ f : V → C³, ContDiff ℝ ∞ f ∧ f =ᵐ[vol] (u : V → C³) := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_norm.continuousOn : ContinuousOn (fun ξ : V => ‖ξ‖) K)
  let r := max 0 R
  have hr : 0 ≤ r := le_max_left _ _
  have hKball : K ⊆ Metric.closedBall (0 : V) r := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    have hξnorm : ‖ξ‖ ≤ R := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hR ξ hξ
    exact hξnorm.trans (le_max_right _ _)
  exact packetFourierBand_exists_smoothRepresentative hr hKball hu

/-- A compact Fourier band gives one bounded Sobolev-coordinate operator
    for every packet in that band. -/
theorem exists_packetFourierBand_sobolevOperator {K : Set V} (hK : IsCompact K) (s : ℝ) :
    ∃ C ≥ (0 : ℝ), ∃ B : Packet →L[ℝ] Packet, ‖B‖ ≤ C ∧
      ∀ u ∈ packetFourierBand K, RepresentsFourierSobolev s u (B u) := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (continuous_annularSobolevWeight s).continuousOn
  let C := max 0 D
  have hC : 0 ≤ C := le_max_left _ _
  let p := K.indicator (annularSobolevWeight s)
  let W (ξ : V) := p ξ • ContinuousLinearMap.id ℝ C³
  have hp : Measurable p :=
    (continuous_annularSobolevWeight s).measurable.indicator hK.isClosed.measurableSet
  have hW : AEStronglyMeasurable W vol := hp.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hb : ∀ᵐ ξ ∂vol, ‖W ξ‖ ≤ C := by
    refine Eventually.of_forall fun ξ => ?_
    have hmul : ‖W ξ‖ ≤ ‖p ξ‖ := by
      rw [show W ξ = p ξ • ContinuousLinearMap.id ℝ C³ from rfl, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
    refine hmul.trans ?_
    by_cases hx : ξ ∈ K
    · rw [show p ξ = annularSobolevWeight s ξ from indicator_of_mem hx _]
      exact (hD ξ hx).trans (le_max_right _ _)
    · rw [show p ξ = 0 from indicator_of_notMem hx _, norm_zero]
      exact hC
  let M := pointwiseL2Operator W hW hC hb
  let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let B := M.comp T
  have hM : ‖M‖ ≤ C := norm_pointwiseL2Operator_le hW hC hb
  have hB : ‖B‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro u
    have h := M.le_of_opNorm_le hM (T u)
    simpa only [B, ContinuousLinearMap.comp_apply, show ‖T u‖ = ‖u‖ from Lp.norm_fourier_eq u] using h
  refine ⟨C, hC, B, hB, fun u hsupp => ?_⟩
  filter_upwards [coeFn_pointwiseL2Operator hW hC hb (T u), hsupp] with ξ hξ hzero
  change M (T u) ξ = annularSobolevWeight s ξ • (𝓕 u) ξ
  rw [hξ]
  change p ξ • (𝓕 u) ξ = annularSobolevWeight s ξ • (𝓕 u) ξ
  by_cases hx : ξ ∈ K
  · rw [show p ξ = annularSobolevWeight s ξ from indicator_of_mem hx _]
  · rw [hzero hx]
    exact (smul_zero (p ξ)).trans (smul_zero (annularSobolevWeight s ξ)).symm

/-- Every member of a band-limited envelope has a smooth representative,
    and all members share one Sobolev-coordinate bound at each order. -/
theorem bandlimited_envelope_regularity {K : Set V} (hK : IsCompact K)
    (W : Submodule ℝ Packet) (hband : W ≤ packetFourierBand K) :
    (∀ u ∈ W, ∃ f : V → C³, ContDiff ℝ ∞ f ∧ f =ᵐ[vol] (u : V → C³)) ∧
    ∀ s : ℝ, ∃ C ≥ (0 : ℝ), ∃ B : Packet →L[ℝ] Packet, ‖B‖ ≤ C ∧
      ∀ u ∈ W, RepresentsFourierSobolev s u (B u) := by
  refine ⟨fun u hu => packetFourierBand_compact_exists_smoothRepresentative hK (hband hu), ?_⟩
  intro s
  obtain ⟨C, hC, B, hB, hrep⟩ := exists_packetFourierBand_sobolevOperator hK s
  exact ⟨C, hC, B, hB, fun u hu => hrep u (hband hu)⟩

end NavierStokes
