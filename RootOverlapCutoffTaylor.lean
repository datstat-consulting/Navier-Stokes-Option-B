import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set

namespace NavierStokes

/-- If a nonnegative cutoff has Taylor remainder at most `(L / 2) * h^2`,
    its squared derivative is bounded by `2 * L` times its value. -/
theorem sq_nonnegativeCutoff_timeDerivative_le
    {c : ℝ → ℝ} {t d L : ℝ} (hc : ∀ r, 0 ≤ c r) (hL : 0 ≤ L)
    (hT : ∀ h : ℝ, |c (t + h) - c t - h * d| ≤ L / 2 * h ^ 2) :
    d ^ 2 ≤ 2 * L * c t := by
  have hn (h : ℝ) : 0 ≤ c t + h * d + L / 2 * h ^ 2 := by
    have hrem := (le_abs_self (c (t + h) - c t - h * d)).trans (hT h)
    linarith [hc (t + h)]
  rcases hL.eq_or_lt with hzero | hpos
  · have hd : d = 0 := by
      by_contra hne
      have h := hn (-(c t + 1) / d)
      rw [← hzero, zero_div, zero_mul, add_zero, div_mul_cancel₀ _ hne] at h
      linarith
    simp [← hzero, hd]
  · have h := mul_nonneg (hn (-d / L)) (show 0 ≤ 2 * L by positivity)
    have he : (c t + (-d / L) * d + L / 2 * (-d / L) ^ 2) * (2 * L) =
        2 * L * c t - d ^ 2 := by
      field_simp [ne_of_gt hpos]
      ring
    rw [he] at h
    linarith

/-- A product cutoff charges its activation to the same product mass
    when the factors obey the nonnegative cutoff derivative bound. -/
theorem sq_cutoffProduct_timeDerivative_le_overlap
    {c m dc dm Lc Lm : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1)
    (hLc : 0 ≤ Lc) (hLm : 0 ≤ Lm)
    (hdc : dc ^ 2 ≤ 2 * Lc * c) (hdm : dm ^ 2 ≤ 2 * Lm * m) :
    |dc * m + c * dm| ^ 2 ≤ 4 * (Lc + Lm) * (c * m) := by
  have hc' : (dc * m) ^ 2 ≤ 2 * Lc * (c * m) := by
    rw [mul_pow]
    calc
      _ ≤ (2 * Lc * c) * m ^ 2 := mul_le_mul_of_nonneg_right hdc (sq_nonneg _)
      _ ≤ (2 * Lc * c) * m := mul_le_mul_of_nonneg_left
        (by rw [pow_two]; exact mul_le_of_le_one_right hm.1 hm.2)
        (mul_nonneg (mul_nonneg (by norm_num) hLc) hc.1)
      _ = _ := by ring
  have hm' : (c * dm) ^ 2 ≤ 2 * Lm * (c * m) := by
    rw [mul_pow]
    calc
      _ ≤ c ^ 2 * (2 * Lm * m) := mul_le_mul_of_nonneg_left hdm (sq_nonneg _)
      _ ≤ c * (2 * Lm * m) := mul_le_mul_of_nonneg_right
        (by rw [pow_two]; exact mul_le_of_le_one_right hc.1 hc.2)
        (mul_nonneg (mul_nonneg (by norm_num) hLm) hm.1)
      _ = _ := by ring
  rw [sq_abs]
  nlinarith [sq_nonneg (dc * m - c * dm)]

/-- Uniform quadratic Taylor bounds control the activation integral by the
    same overlap integral for any nonnegative integrable phase density. -/
theorem integrable_cutoffProductActivation_and_integral_le_overlap
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {t Lc Lm : ℝ}
    (hLc : 0 ≤ Lc) (hLm : 0 ≤ Lm)
    (c m : ℝ → X → ℝ) (dc dm ρ : X → ℝ)
    (hc : ∀ r x, c r x ∈ Icc (0 : ℝ) 1) (hm : ∀ r x, m r x ∈ Icc (0 : ℝ) 1)
    (hcm : Measurable (c t)) (hmm : Measurable (m t))
    (hdcm : Measurable dc) (hdmm : Measurable dm)
    (hcT : ∀ h x, |c (t + h) x - c t x - h * dc x| ≤ Lc / 2 * h ^ 2)
    (hmT : ∀ h x, |m (t + h) x - m t x - h * dm x| ≤ Lm / 2 * h ^ 2)
    (hρ : Integrable ρ μ) (hρ₀ : ∀ᵐ x ∂μ, 0 ≤ ρ x) :
    let overlap (x : X) := (c t x * m t x) * ρ x
    let activation (x : X) := |dc x * m t x + c t x * dm x| ^ 2 * ρ x
    Integrable overlap μ ∧ Integrable activation μ ∧
      (∫ x, activation x ∂μ) ≤ 4 * (Lc + Lm) * ∫ x, overlap x ∂μ := by
  intro overlap activation
  have hoverlap : Integrable overlap μ := by
    refine hρ.mono ((hcm.mul hmm).aestronglyMeasurable.mul hρ.aestronglyMeasurable) ?_
    filter_upwards [hρ₀] with x hx
    change ‖(c t x * m t x) * ρ x‖ ≤ ‖ρ x‖
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hc t x).1 (hm t x).1) hx),
      Real.norm_of_nonneg hx]
    exact mul_le_of_le_one_left hx (mul_le_one₀ (hc t x).2 (hm t x).1 (hm t x).2)
  have hactivation : AEStronglyMeasurable activation μ := by
    dsimp only [activation]
    simp only [sq_abs]
    exact (((hdcm.mul hmm).add (hcm.mul hdmm)).pow_const 2).aestronglyMeasurable.mul
      hρ.aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂μ, activation x ≤ 4 * (Lc + Lm) * overlap x := by
    filter_upwards [hρ₀] with x hx
    have hdc := sq_nonnegativeCutoff_timeDerivative_le (fun r => (hc r x).1) hLc (fun h => hcT h x)
    have hdm := sq_nonnegativeCutoff_timeDerivative_le (fun r => (hm r x).1) hLm (fun h => hmT h x)
    change |dc x * m t x + c t x * dm x| ^ 2 * ρ x ≤ 4 * (Lc + Lm) * ((c t x * m t x) * ρ x)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (sq_cutoffProduct_timeDerivative_le_overlap (hc t x) (hm t x) hLc hLm hdc hdm) hx
  have hmajor := hoverlap.const_mul (4 * (Lc + Lm))
  have hint : Integrable activation μ := by
    apply hmajor.mono' hactivation
    filter_upwards [hpoint, hρ₀] with x hx hρx
    rwa [Real.norm_of_nonneg (show 0 ≤ activation x from mul_nonneg (sq_nonneg _) hρx)]
  refine ⟨hoverlap, hint, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hint hmajor hpoint

end NavierStokes
