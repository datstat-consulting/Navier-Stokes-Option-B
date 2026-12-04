import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Norm of the rank-one source tensor

Put the frequency and vector-component index in the same measure space. The
bilinear tensor on two copies of that space has Hilbert norm equal to the
square of the norm of the weighted amplitude on one copy.
-/

open MeasureTheory
open scoped ENNReal

namespace NavierStokes

def sourceTensor {X Y : Type*} (f : X → ℂ) (g : Y → ℂ) (z : X × Y) : ℂ := f z.1 * g z.2

private theorem ennreal_rpow_two_nat (x : ℝ≥0∞) : x ^ (2 : ℝ) = x ^ (2 : ℕ) :=
  ENNReal.rpow_natCast x 2

private theorem eLpNorm_two_eq {X : Type*} [MeasurableSpace X] (f : X → ℂ) (μ : Measure X) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  have h := eLpNorm_eq_lintegral_rpow_enorm_toReal (f := f) (μ := μ) (p := (2 : ℝ≥0∞))
    (by norm_num) (by norm_num)
  simpa only [ENNReal.toReal_ofNat, ennreal_rpow_two_nat] using h

theorem sourceTensor_lintegral_sq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {f : X → ℂ} {g : Y → ℂ}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, ‖sourceTensor f g z‖ₑ ^ (2 : ℕ) ∂μ.prod ν) =
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) * (∫⁻ y, ‖g y‖ₑ ^ (2 : ℕ) ∂ν) := by
  simp only [sourceTensor, enorm_mul, mul_pow]
  exact lintegral_prod_mul (hf.enorm.pow_const 2).aemeasurable (hg.enorm.pow_const 2).aemeasurable

theorem sourceTensor_memLp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {f : X → ℂ} {g : Y → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hf₂ : MemLp f 2 μ) (hg₂ : MemLp g 2 ν) :
    MemLp (sourceTensor f g) 2 (μ.prod ν) := by
  have hF : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) < ∞ := by
    simpa only [ENNReal.toReal_ofNat, ennreal_rpow_two_nat] using
      (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (f := f) (μ := μ) (p := (2 : ℝ≥0∞))
        (by norm_num) (by norm_num)).mp hf₂.eLpNorm_lt_top
  have hG : (∫⁻ y, ‖g y‖ₑ ^ (2 : ℕ) ∂ν) < ∞ := by
    simpa only [ENNReal.toReal_ofNat, ennreal_rpow_two_nat] using
      (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (f := g) (μ := ν) (p := (2 : ℝ≥0∞))
        (by norm_num) (by norm_num)).mp hg₂.eLpNorm_lt_top
  refine ⟨((hf.comp measurable_fst).mul (hg.comp measurable_snd)).aestronglyMeasurable,
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).mpr ?_⟩
  simpa only [ENNReal.toReal_ofNat, ennreal_rpow_two_nat, sourceTensor_lintegral_sq hf hg] using
    ENNReal.mul_lt_top hF hG

theorem eLpNorm_two_sourceTensor {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {f : X → ℂ} {g : Y → ℂ}
    (hf : Measurable f) (hg : Measurable g) :
    eLpNorm (sourceTensor f g) 2 (μ.prod ν) = eLpNorm f 2 μ * eLpNorm g 2 ν := by
  rw [eLpNorm_two_eq, sourceTensor_lintegral_sq hf hg,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), ← eLpNorm_two_eq, ← eLpNorm_two_eq]

noncomputable def sourceTensorL2 {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X → ℂ} (hf : Measurable f) (hf₂ : MemLp f 2 μ) : Lp ℂ 2 (μ.prod μ) :=
  (sourceTensor_memLp hf hf hf₂ hf₂).toLp (sourceTensor f f)

theorem norm_sourceTensorL2 {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X → ℂ} (hf : Measurable f) (hf₂ : MemLp f 2 μ) :
    ‖sourceTensorL2 hf hf₂‖ = ‖hf₂.toLp f‖ ^ 2 := by
  rw [sourceTensorL2, Lp.norm_toLp, Lp.norm_toLp, eLpNorm_two_sourceTensor hf hf, ENNReal.toReal_mul, pow_two]

end NavierStokes
