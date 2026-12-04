import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-!
# The low-frequency strip of the anti-Wick symbol

The raw radial mask has a steep transition. Convolution bounds its strip
correction by the strip volume times a spatially integrable kernel bound.
The convolution estimate also applies when the kernel is a derivative of
the Wigner distribution.
-/

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

theorem exists_raw_low_frequency_mask_deriv_eq {θ : ℝ → ℝ}
    (hθ : Differentiable ℝ θ) (hθ₁ : θ 1 = 1) (hθ₂ : θ 2 = 0)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ r ∈ Ioo (1 / (2 * Λ)) (1 / Λ), deriv (fun q => θ (Λ⁻¹ / q)) r = 2 * Λ := by
  have hΛ₂ : 0 < 2 * Λ := by positivity
  let a : ℝ := 1 / (2 * Λ)
  let b : ℝ := 1 / Λ
  have ha : 0 < a := one_div_pos.mpr hΛ₂
  have hab : a < b := by
    dsimp [a, b]
    exact one_div_lt_one_div_of_lt hΛ (by linarith)
  have hnonzero {q : ℝ} (hq : q ∈ Icc a b) : q ≠ 0 := (ha.trans_le hq.1).ne'
  have hcont : ContinuousOn (fun q => θ (Λ⁻¹ / q)) (Icc a b) :=
    hθ.continuous.comp_continuousOn (continuousOn_const.div continuousOn_id fun _ => hnonzero)
  have hdiff : DifferentiableOn ℝ (fun q => θ (Λ⁻¹ / q)) (Ioo a b) := by
    intro q hq
    have hinv : DifferentiableAt ℝ (fun t : ℝ => Λ⁻¹ / t) q :=
      (differentiableAt_const (c := Λ⁻¹)).div differentiableAt_id (hnonzero (Ioo_subset_Icc_self hq))
    exact ((hθ _).comp q hinv).differentiableWithinAt
  obtain ⟨r, hr, heq⟩ := exists_deriv_eq_slope _ hab hcont hdiff
  have ha' : Λ⁻¹ / a = 2 := by dsimp [a]; field_simp
  have hb' : Λ⁻¹ / b = 1 := by dsimp [b]; field_simp
  refine ⟨r, hr, ?_⟩
  rw [heq, ha', hb', hθ₁, hθ₂, sub_zero]
  apply (div_eq_iff (sub_ne_zero.mpr hab.ne')).2
  dsimp [a, b]
  field_simp; ring

/-- Uniform volume bound for the low-frequency correction when placed on
    a translated kernel. The majorant is uniform in the frequency variable. -/
theorem enorm_low_strip_convolution_le {X Y F : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ Y] [SecondCountableTopology Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure X) [SFinite μ] [μ.IsNegInvariant] [μ.IsAddLeftInvariant]
    (ν : Measure Y) [ν.IsAddHaarMeasure] {ε : ℝ} (hε : 0 ≤ ε)
    {e : X × Y → ℝ} (he : ∀ p, ‖e p‖ ≤ 1)
    (hsupp : ∀ p, p.2 ∉ Metric.closedBall 0 ε → e p = 0)
    {W : X → Y → F} {G : X → ℝ≥0∞} (hG : Measurable G)
    (hbound : ∀ x y, ‖W x y‖ₑ ≤ G x) (x : X) (y : Y) :
    ‖∫ p : X × Y, e p • W (x - p.1) (y - p.2) ∂(μ.prod ν)‖ₑ ≤
      (ENNReal.ofReal (ε ^ Module.finrank ℝ Y) * ν (Metric.ball 0 1)) * ∫⁻ z, G z ∂μ := by
  let S : Set Y := Metric.closedBall 0 ε
  let D (p : X × Y) := S.indicator (fun _ => G (x - p.1)) p.2
  have hshift : Measurable (fun z => G (x - z)) :=
    hG.comp (continuous_const.sub continuous_id).measurable
  have hD' : D = S.indicator (fun _ => (1 : ℝ≥0∞)) ∘ Prod.snd * (fun p => G (x - p.1)) := by
    funext p
    by_cases hp : p.2 ∈ S <;> simp [D, hp]
  have hD : Measurable D := by
    rw [hD']
    exact ((measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp measurable_snd).mul
      (hshift.comp measurable_fst)
  have hrow (z : X) : (∫⁻ w, D (z, w) ∂ν) = G (x - z) * ν S := by
    change (∫⁻ w, S.indicator (fun _ => G (x - z)) w ∂ν) = _
    exact lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _
  have hpres : MeasurePreserving (fun z => x + -z) μ μ :=
    (measurePreserving_add_left μ x).comp μ.measurePreserving_neg
  calc
    _ ≤ ∫⁻ p, ‖e p • W (x - p.1) (y - p.2)‖ₑ ∂(μ.prod ν) := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ p, D p ∂(μ.prod ν) := by
      apply lintegral_mono
      intro p
      by_cases hp : p.2 ∈ S
      · change ‖e p • W (x - p.1) (y - p.2)‖ₑ ≤ D p
        have he' : ‖e p‖ₑ ≤ 1 := by
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (he p)
        rw [show D p = G (x - p.1) by simp [D, hp], enorm_smul]
        simpa only [one_mul] using mul_le_mul' he' (hbound (x - p.1) (y - p.2))
      · simp [hsupp p hp, D, hp]
    _ = ∫⁻ z, G (x - z) * ν S ∂μ := by rw [lintegral_prod D hD.aemeasurable]; simp only [hrow]
    _ = _ := by
      rw [lintegral_mul_const _ hshift]
      rw [show (∫⁻ z, G (x - z) ∂μ) = ∫⁻ z, G z ∂μ by simpa [sub_eq_add_neg] using hpres.lintegral_comp hG]
      rw [show ν S = _ from ν.addHaar_closedBall 0 hε, mul_comm]

/-- For every derivative order of a Schwartz window, the strip convolution
    is bounded by a finite constant times the volume factor. -/
theorem exists_schwartz_low_strip_convolution_bound {X Y F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ X] [SecondCountableTopology X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ Y] [SecondCountableTopology Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure X) [μ.IsAddHaarMeasure] [μ.IsNegInvariant] (ν : Measure Y) [ν.IsAddHaarMeasure]
    (W : 𝓢(X × Y, F)) (n : ℕ) : ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (ε : ℝ), 0 ≤ ε → ∀ e : X × Y → ℝ,
      (∀ p, ‖e p‖ ≤ 1) → (∀ p, p.2 ∉ Metric.closedBall 0 ε → e p = 0) → ∀ x y,
      ‖∫ p : X × Y, e p • (iteratedFDeriv ℝ n W) (x - p.1, y - p.2) ∂(μ.prod ν)‖ₑ ≤
        ENNReal.ofReal (ε ^ Module.finrank ℝ Y) * C := by
  let k := μ.integrablePower
  let B : ℝ := 2 ^ k * ((Finset.Iic (k, n)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) W
  let g (x : X) : ℝ := B / (1 + ‖x‖) ^ k
  have hgcont : Continuous g :=
    continuous_const.div ((continuous_const.add continuous_norm).pow k) fun x => by positivity
  have hgint : Integrable g μ := by
    convert μ.integrable_pow_neg_integrablePower.const_mul B using 1
    funext x
    simp [g, k, zpow_neg, zpow_natCast, div_eq_mul_inv]
  let G (x : X) := ENNReal.ofReal (g x)
  have hG : Measurable G := hgcont.measurable.ennreal_ofReal
  have hGfin : ∫⁻ z, G z ∂μ < ∞ := hgint.lintegral_lt_top
  have hbound (x : X) (y : Y) : ‖(iteratedFDeriv ℝ n W) (x, y)‖ₑ ≤ G x := by
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by positivity : 0 < (1 + ‖x‖) ^ k)).mpr
    rw [mul_comm]
    have hnorm : ‖x‖ ≤ ‖(x, y)‖ := le_max_left _ _
    calc
      _ ≤ (1 + ‖(x, y)‖) ^ k * ‖(iteratedFDeriv ℝ n W) (x, y)‖ := by gcongr
      _ ≤ B := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n)) le_rfl le_rfl W _
  let C := ν (Metric.ball 0 1) * ∫⁻ z, G z ∂μ
  refine ⟨C, ENNReal.mul_lt_top measure_ball_lt_top hGfin, fun ε hε e he hsupp x y => ?_⟩
  simpa only [C, mul_assoc] using enorm_low_strip_convolution_le μ ν hε he hsupp hG hbound x y

end NavierStokes
