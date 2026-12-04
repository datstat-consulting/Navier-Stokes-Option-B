import LacunaryEnergyLimit
import LacunaryWeakLimit
import AffineCutoff
import AffineMetricLp
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Residual work and spatial exhaustion of the metric energy inequality

The energy residual is paired at a fixed cutoff radius. The boundary work
may survive this first limit, so the spatial cutoff is then exhausted.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

/-- Time Hölder for the dual pairing of the residual and the localized
    energy test, with exponents `4/3` and `4`. -/
theorem integrable_and_abs_integral_energy_residual_le {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure X} {R : X → H →L[ℝ] ℝ} {v : X → H}
    (hR : MemLp R (4 / 3) μ) (hv : MemLp v 4 μ) :
    Integrable (fun x => R x (v x)) μ ∧
      |∫ x, R x (v x) ∂μ| ≤ (eLpNorm R (4 / 3) μ).toReal * (eLpNorm v 4 μ).toReal := by
  have hpq : Real.HolderConjugate (4 / 3) 4 := by rw [Real.holderConjugate_iff]; norm_num
  have hp : (4 / 3 : ℝ≥0∞).toReal = (4 / 3 : ℝ) := by norm_num [ENNReal.toReal_div]
  have hholder : (∫⁻ x, ‖R x‖ₑ * ‖v x‖ₑ ∂μ) ≤ eLpNorm R (4 / 3) μ * eLpNorm v 4 μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (4 / 3 : ℝ≥0∞)) (by norm_num) (by finiteness),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (4 : ℝ≥0∞)) (by norm_num) (by finiteness), hp]
    simpa only [Pi.mul_apply, ENNReal.toReal_ofNat] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
      hR.aestronglyMeasurable.enorm hv.aestronglyMeasurable.enorm
  have hle : (∫⁻ x, ‖R x (v x)‖ₑ ∂μ) ≤ eLpNorm R (4 / 3) μ * eLpNorm v 4 μ :=
    (lintegral_mono fun x => by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((R x).le_opNorm _)).trans hholder
  have hfinite := ENNReal.mul_ne_top hR.eLpNorm_lt_top.ne hv.eLpNorm_lt_top.ne
  have hmeas : AEStronglyMeasurable (fun x => R x (v x)) μ :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hR.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  refine ⟨⟨hmeas, hasFiniteIntegral_iff_enorm.2 (hle.trans_lt (lt_top_iff_ne_top.mpr hfinite))⟩, ?_⟩
  calc
    _ ≤ ∫ x, ‖R x (v x)‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun x => R x (v x))
    _ = _ := integral_norm_eq_lintegral_enorm hmeas
    _ ≤ _ := by simpa only [ENNReal.toReal_mul] using ENNReal.toReal_mono hfinite hle

/-- At fixed cutoff radius, a vanishing `L^(4/3)` residual gives vanishing
    energy work against uniformly `L⁴` tests. -/
theorem tendsto_integral_energy_residual_zero {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure X}
    {R : ℕ → X → H →L[ℝ] ℝ} {v : ℕ → X → H} {C : ℝ}
    (hR : ∀ n, MemLp (R n) (4 / 3) μ) (hv : ∀ n, MemLp (v n) 4 μ)
    (hBound : ∀ᶠ n in atTop, (eLpNorm (v n) 4 μ).toReal ≤ C)
    (hlim : Tendsto (fun n => (eLpNorm (R n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, R n x (v n x) ∂μ) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero, Real.norm_eq_abs]
  refine squeeze_zero' (g := fun n => (eLpNorm (R n) (4 / 3) μ).toReal * C)
    (Eventually.of_forall fun _ => abs_nonneg _) ?_ ?_
  · filter_upwards [hBound] with n hn
    exact (integrable_and_abs_integral_energy_residual_le (hR n) (hv n)).2.trans
      (mul_le_mul_of_nonneg_left hn ENNReal.toReal_nonneg)
  · simpa only [zero_mul] using hlim.mul_const C

/-- The pressure flux across a scaled cutoff has a factor `1/R`. The measure
    can include time, and the velocity is the one-form with its index raised. -/
theorem abs_integral_scaledCutoff_pressureFlux_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {y : X → Space} (hy : AEStronglyMeasurable y μ) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ x, |χ x| ≤ 1) {D R : ℝ} (hD : 0 ≤ D) (hR : 0 < R)
    (hgrad : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (u : Lp Space 2 μ) (p : Lp ℝ 2 μ) :
    |∫ x, 2 * scaledCutoff R χ (y x) * fderiv ℝ (scaledCutoff R χ) (y x) (u x) * p x ∂μ| ≤
      2 * (R⁻¹ * D) * ‖u‖ * ‖p‖ := by
  let A (x : X) := fderiv ℝ (scaledCutoff R χ) (y x)
  let a (x : X) := 2 * scaledCutoff R χ (y x)
  have hcut : ContDiff ℝ ∞ (scaledCutoff R χ) :=
    hχ.comp (R⁻¹ • ContinuousLinearMap.id ℝ Space).contDiff
  have ha : AEStronglyMeasurable a μ := (continuous_const.mul hcut.continuous).comp_aestronglyMeasurable hy
  have ha₂ : ∀ᵐ x ∂μ, |a x| ≤ 2 := Eventually.of_forall fun x => by
    dsimp only [a, scaledCutoff]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hχb (R⁻¹ • y x)) (by norm_num : (0 : ℝ) ≤ 2)
  have hA : AEStronglyMeasurable A μ := (hcut.continuous_fderiv (by simp)).comp_aestronglyMeasurable hy
  have hC : 0 ≤ R⁻¹ * D := mul_nonneg (inv_nonneg.mpr hR.le) hD
  have hAb : ∀ᵐ x ∂μ, ‖A x‖ ≤ R⁻¹ * D := Eventually.of_forall fun x => by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro v
    change ‖fderiv ℝ (scaledCutoff R χ) (y x) v‖ ≤ _
    rw [fderiv_scaledCutoff_apply (hχ.differentiable (by simp)), norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ χ (R⁻¹ • y x)).le_of_opNorm_le (hgrad _) v)
      (inv_nonneg.mpr hR.le)
  let B := pointwiseL2Operator A hA hC hAb
  have hBu : ‖B u‖ ≤ (R⁻¹ * D) * ‖u‖ := B.le_of_opNorm_le (norm_pointwiseL2Operator_le hA hC hAb) u
  calc
    _ = |weightedL2ProductIntegral a (B u) p| := by
      apply congrArg abs
      apply integral_congr_ae
      filter_upwards [coeFn_pointwiseL2Operator hA hC hAb u] with x hx
      change a x * A x (u x) * p x = a x * (B u x * p x)
      rw [show B u x = A x (u x) from hx, mul_assoc]
    _ ≤ 2 * ‖B u‖ * ‖p‖ := abs_weightedL2ProductIntegral_le a (B u) p (by norm_num) ha ha₂
    _ ≤ _ := by
      calc
        _ ≤ 2 * ((R⁻¹ * D) * ‖u‖) * ‖p‖ := by gcongr
        _ = _ := by ring

/-- The cutoff boundary error is sent to zero after the limit at each fixed
    cutoff. Each cutoff equals one on its interior exhaustion set. -/
theorem integrable_and_energy_balance_of_cutoff_exhaustion {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {U : ℕ → Set X} {χ : ℕ → X → ℝ} {d : X → ℝ} {ν E₀ E₁ : ℝ}
    {initial terminal boundary : ℕ → ℝ} (hν : 0 < ν)
    (hm : ∀ j, MeasurableSet (U j)) (hU : Monotone U) (hcover : ⋃ j, U j = univ)
    (hχ : ∀ j x, x ∈ U j → χ j x = 1) (hd : Measurable d) (hnonneg : ∀ x, 0 ≤ d x)
    (hint : ∀ j, Integrable (fun x => χ j x ^ 2 * d x) μ)
    (h₀ : Tendsto initial atTop (𝓝 E₀)) (h₁ : Tendsto terminal atTop (𝓝 E₁))
    (hb : Tendsto boundary atTop (𝓝 0))
    (hbalance : ∀ j, terminal j + ν * (∫ x, χ j x ^ 2 * d x ∂μ) ≤ initial j + boundary j) :
    Integrable d μ ∧ E₁ + ν * (∫ x, d x ∂μ) ≤ E₀ := by
  have hi (j : ℕ) : IntegrableOn d (U j) μ := by
    refine (hint j).integrableOn.congr ((ae_restrict_iff' (hm j)).2 (Eventually.of_forall fun x hx => ?_))
    simp [hχ j x hx]
  refine integrable_and_energy_balance_of_local_dissipation hν hm hU hcover hd hnonneg hi fun j => ?_
  have hr : Tendsto (fun k => initial k + boundary k) atTop (𝓝 E₀) := by
    simpa only [add_zero] using h₀.add hb
  apply le_of_tendsto_of_tendsto (h₁.add_const (ν * (∫ x in U j, d x ∂μ))) hr
  filter_upwards [eventually_ge_atTop j] with k hjk
  have hle : (∫ x in U j, d x ∂μ) ≤ ∫ x, χ k x ^ 2 * d x ∂μ := by
    rw [← integral_indicator (hm j)]
    refine integral_mono ((integrable_indicator_iff (hm j)).2 (hi j)) (hint k) fun x => ?_
    by_cases hx : x ∈ U j
    · simp [hx, hχ k x (hU hjk hx)]
    · simpa only [indicator_of_notMem hx] using mul_nonneg (sq_nonneg (χ k x)) (hnonneg x)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hle hν.le) (terminal k)).trans (hbalance k)

end NavierStokes
