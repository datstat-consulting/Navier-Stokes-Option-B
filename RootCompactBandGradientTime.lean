import AffineBandlimitedRegularity
import AffineFourierDissipation

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- On a compact band the radial Fourier derivative is represented by
    one bounded operator on all the packets. -/
theorem exists_radialFourierGradient_operator {K : Set V} (hK : IsCompact K) :
    ∃ H ≥ (0 : ℝ), ∃ Q : Packet →L[ℝ] Packet, ‖Q‖ ≤ H ∧
      ∀ u ∈ packetFourierBand K,
        (Q u : V → C³) =ᵐ[vol] radialFourierGradient u := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.continuousOn : ContinuousOn (fun ξ : V => ‖ξ‖) K)
  let H := 2 * Real.pi * max 0 R
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let w := K.indicator (fun ξ : V => 2 * Real.pi * ‖ξ‖)
  let A (ξ : V) := w ξ • ContinuousLinearMap.id ℝ C³
  have hw : Measurable w :=
    (continuous_const.mul continuous_norm).measurable.indicator hK.isClosed.measurableSet
  have hm : AEStronglyMeasurable A vol := hw.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hbound : ∀ᵐ ξ ∂vol, ‖A ξ‖ ≤ H := Eventually.of_forall fun ξ => by
    have hA : ‖A ξ‖ ≤ ‖w ξ‖ := by
      change ‖w ξ • ContinuousLinearMap.id ℝ C³‖ ≤ ‖w ξ‖
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
    refine hA.trans ?_
    by_cases hξ : ξ ∈ K
    · have hRadius : ‖ξ‖ ≤ R := by
        simpa only [Real.norm_of_nonneg (norm_nonneg ξ)] using hR ξ hξ
      rw [show w ξ = 2 * Real.pi * ‖ξ‖ from indicator_of_mem hξ _,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hRadius.trans (le_max_right _ _)) (by positivity)
    · rw [show w ξ = 0 from indicator_of_notMem hξ _, norm_zero]
      exact hH
  let M := pointwiseL2Operator A hm hH hbound
  let F := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let Q := M.comp F
  have hM : ‖M‖ ≤ H := norm_pointwiseL2Operator_le hm hH hbound
  have hQ : ‖Q‖ ≤ H := ContinuousLinearMap.opNorm_le_bound Q hH fun u => by
    change ‖M (F u)‖ ≤ H * ‖u‖
    rw [← Lp.norm_fourier_eq u]
    exact M.le_of_opNorm_le hM (F u)
  refine ⟨H, hH, Q, hQ, fun u hu => ?_⟩
  filter_upwards [coeFn_pointwiseL2Operator hm hH hbound (F u), hu] with ξ hξ hzero
  change M (F u) ξ = radialFourierGradient u ξ
  rw [hξ, radialFourierGradient]
  change w ξ • (𝓕 u : Packet) ξ = ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • (𝓕 u : Packet) ξ
  by_cases hξK : ξ ∈ K
  · rw [show w ξ = 2 * Real.pi * ‖ξ‖ from indicator_of_mem hξK _]
    apply WithLp.ofLp_injective 2
    funext i
    change (2 * Real.pi * ‖ξ‖ : ℝ) • ((𝓕 u : Packet) ξ).ofLp i =
      ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • ((𝓕 u : Packet) ξ).ofLp i
    exact Complex.real_smul
  · rw [hzero hξK]
    exact (smul_zero (w ξ) : w ξ • (0 : C³) = 0).trans
      (smul_zero ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) : _ • (0 : C³) = 0).symm

/-- One fixed normalized Fourier band and a time support of bounded
    measure turn the spatial energy cap into a radial dissipation budget. -/
theorem exists_compactBand_radialFourierGradient_time_budget {K : Set V} (hK : IsCompact K) :
    ∃ H ≥ (0 : ℝ), ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] {J : Set ℝ},
      MeasurableSet J → ∀ (W : ℝ → Packet) (_ : AEStronglyMeasurable W μ),
      (∀ t, W t ∈ packetFourierBand K) → (∀ᵐ t ∂μ, t ∉ J → W t = 0) →
      ∀ {E : ℝ}, 0 ≤ E → (∀ᵐ t ∂μ, ‖W t‖ ≤ E) →
      let g (t : ℝ) := ∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2
      Integrable g μ ∧ (∫ t, g t ∂μ) ≤ H ^ 2 * E ^ 2 * (μ J).toReal := by
  obtain ⟨H, hH, Q, hQ, hrep⟩ := exists_radialFourierGradient_operator hK
  refine ⟨H, hH, ?_⟩
  intro μ _ J hJ W hW hband hzero E hE hEnergy g
  have hEq (t : ℝ) : g t = ‖Q (W t)‖ ^ 2 := by
    dsimp only [g]
    rw [← integral_sq_norm_lp_eq (Q (W t))]
    exact integral_congr_ae ((hrep (W t) (hband t)).symm.mono fun _ hξ =>
      congrArg (fun v : C³ => ‖v‖ ^ 2) hξ)
  let a := J.indicator (fun _ => H ^ 2 * E ^ 2)
  have ha : Integrable a μ := (integrable_const _).indicator hJ
  have hg : AEStronglyMeasurable g μ :=
    ((Q.continuous.comp_aestronglyMeasurable hW).norm.pow 2).congr
      (Eventually.of_forall fun t => (hEq t).symm)
  have hpoint : ∀ᵐ t ∂μ, g t ≤ a t := by
    filter_upwards [hzero, hEnergy] with t hzero hEnergy
    rw [hEq]
    by_cases ht : t ∈ J
    · rw [show a t = H ^ 2 * E ^ 2 from indicator_of_mem ht _, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((Q.le_of_opNorm_le hQ (W t)).trans (mul_le_mul_of_nonneg_left hEnergy hH)) 2
    · rw [show a t = 0 from indicator_of_notMem ht _, hzero ht, map_zero, norm_zero, zero_pow (by decide)]
  have hgInt : Integrable g μ := ha.mono' hg <| hpoint.mono fun t ht => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact ht
  refine ⟨hgInt, (integral_mono_ae hgInt ha hpoint).trans_eq ?_⟩
  dsimp only [a]
  rw [integral_indicator hJ, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]

end NavierStokes
