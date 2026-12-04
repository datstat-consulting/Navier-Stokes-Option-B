import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Filter MeasureTheory
open scoped ENNReal

namespace NavierStokes

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem holderFourTwelveThree : ENNReal.HolderTriple 4 12 3 := by
  have h₄ : (4 : ℝ≥0∞)⁻¹ = 3 * (12 : ℝ≥0∞)⁻¹ := by
    rw [show (12 : ℝ≥0∞) = 3 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h₃ : (3 : ℝ≥0∞)⁻¹ = 4 * (12 : ℝ≥0∞)⁻¹ := by
    rw [show (12 : ℝ≥0∞) = 4 * 3 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  refine ⟨?_⟩
  calc
    _ = 3 * (12 : ℝ≥0∞)⁻¹ + 1 * (12 : ℝ≥0∞)⁻¹ := by rw [h₄, one_mul]
    _ = 4 * (12 : ℝ≥0∞)⁻¹ := by rw [← add_mul]; norm_num
    _ = _ := h₃.symm

private theorem eLpNorm_sqrt_norm_eq
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    (f : X → E) {p q : ℝ≥0∞} (hpq : p * ENNReal.ofReal (1 / 2 : ℝ) = q) :
    eLpNorm (fun x => Real.sqrt ‖f x‖) p μ = eLpNorm f q μ ^ (1 / 2 : ℝ) := by
  simpa only [Real.sqrt_eq_rpow, hpq] using
    (eLpNorm_norm_rpow (μ := μ) (p := p) f (by norm_num : (0 : ℝ) < 1 / 2))

/-- Hölder on two square-root factors gives the spatial interpolation
    estimate on a field that lies in both endpoint spaces. -/
theorem exists_memLp_three_norm_sq_le_of_two_six
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    {f : X → E} (h₂ : MemLp f 2 μ) (h₆ : MemLp f 6 μ) :
    ∃ h₃ : MemLp f 3 μ, ‖h₃.toLp f‖ ^ 2 ≤ ‖h₂.toLp f‖ * ‖h₆.toLp f‖ := by
  letI : ENNReal.HolderTriple 4 12 3 := holderFourTwelveThree
  let r := fun x => Real.sqrt ‖f x‖
  have hr : AEStronglyMeasurable r μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable h₂.aestronglyMeasurable.norm
  have hp₄ : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 2 := by
    calc
      _ = ENNReal.ofReal ((4 : ℝ) * (1 / 2)) := by
        simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
      _ = _ := by norm_num
  have hp₁₂ : (12 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 6 := by
    calc
      _ = ENNReal.ofReal ((12 : ℝ) * (1 / 2)) := by
        simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 12), ENNReal.ofReal_ofNat]
      _ = _ := by norm_num
  have hn₄ : eLpNorm r 4 μ = eLpNorm f 2 μ ^ (1 / 2 : ℝ) := eLpNorm_sqrt_norm_eq f hp₄
  have hn₁₂ : eLpNorm r 12 μ = eLpNorm f 6 μ ^ (1 / 2 : ℝ) := eLpNorm_sqrt_norm_eq f hp₁₂
  have h₄ : MemLp r 4 μ := ⟨hr, by
    rw [hn₄]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h₂.eLpNorm_lt_top.ne⟩
  have h₁₂ : MemLp r 12 μ := ⟨hr, by
    rw [hn₁₂]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h₆.eLpNorm_lt_top.ne⟩
  have hfactor : (fun x => r x * r x) = fun x => ‖f x‖ := by
    funext x
    exact (pow_two _).symm.trans (Real.sq_sqrt (norm_nonneg (f x)))
  have h₃ : MemLp f 3 μ := by
    have h : MemLp (fun x => r x * r x) 3 μ := h₁₂.mul' h₄
    rw [hfactor] at h
    exact h.of_le h₂.aestronglyMeasurable (ae_of_all μ fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg (f x))])
  have hHolder : eLpNorm f 3 μ ≤ eLpNorm r 4 μ * eLpNorm r 12 μ := by
    have h := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 12) (r := 3) hr hr
    change eLpNorm (fun x => r x * r x) 3 μ ≤ eLpNorm r 4 μ * eLpNorm r 12 μ at h
    rwa [hfactor, eLpNorm_norm] at h
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top h₄.eLpNorm_lt_top.ne h₁₂.eLpNorm_lt_top.ne) hHolder
  rw [hn₄, hn₁₂, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hreal
  have hn : ‖h₃.toLp f‖ ≤ Real.sqrt ‖h₂.toLp f‖ * Real.sqrt ‖h₆.toLp f‖ := by
    simpa only [Lp.norm_toLp] using hreal
  refine ⟨h₃, ?_⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg (h₃.toLp f)) hn 2
  simpa only [mul_pow, Real.sq_sqrt (norm_nonneg (h₂.toLp f)),
    Real.sq_sqrt (norm_nonneg (h₆.toLp f))] using hsq

/-- The three norms in the interpolation estimate refer to a common
    representative of the same spatial slice. -/
theorem norm_lp_three_sq_le_of_ae_same_slice
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    (z₂ : Lp E 2 μ) (z₃ : Lp E 3 μ) (z₆ : Lp E 6 μ)
    (h₂₃ : (z₂ : X → E) =ᵐ[μ] (z₃ : X → E))
    (h₃₆ : (z₃ : X → E) =ᵐ[μ] (z₆ : X → E)) :
    ‖z₃‖ ^ 2 ≤ ‖z₂‖ * ‖z₆‖ := by
  let f : X → E := z₃
  have h₂ : MemLp f 2 μ := (Lp.memLp z₂).ae_eq h₂₃
  have h₆ : MemLp f 6 μ := (Lp.memLp z₆).ae_eq h₃₆.symm
  obtain ⟨h₃, hnorm⟩ := exists_memLp_three_norm_sq_le_of_two_six h₂ h₆
  have eq₂ : h₂.toLp f = z₂ := Lp.ext (h₂.coeFn_toLp.trans h₂₃.symm)
  have eq₃ : h₃.toLp f = z₃ := Lp.ext h₃.coeFn_toLp
  have eq₆ : h₆.toLp f = z₆ := Lp.ext (h₆.coeFn_toLp.trans h₃₆)
  simpa only [eq₂, eq₃, eq₆] using hnorm

private theorem exists_memLp_four_norm_sq_le_of_ae_bound
    {T E F : Type*} [MeasurableSpace T] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure T} {w : T → E} {z : T → F} (hw : AEStronglyMeasurable w μ)
    (hz : MemLp z 2 μ) {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ᵐ t ∂μ, ‖w t‖ ^ 2 ≤ A * ‖z t‖) :
    ∃ h₄ : MemLp w 4 μ, ‖h₄.toLp w‖ ^ 2 ≤ A * ‖hz.toLp z‖ := by
  have hs : ∀ᵐ t ∂μ, ‖‖w t‖ ^ (2 : ℕ)‖ ≤ ‖(A • (fun t => ‖z t‖)) t‖ := by
    filter_upwards [hbound] with t ht
    simpa only [Real.norm_of_nonneg (sq_nonneg _), Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg hA, Real.norm_of_nonneg (norm_nonneg (z t))] using ht
  have hsq : MemLp (fun t => ‖w t‖ ^ (2 : ℕ)) 2 μ :=
    (hz.norm.const_smul A).of_le (hw.norm.pow 2) hs
  have hdiv : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by simp)
  have h₄ : MemLp w 4 μ :=
    (memLp_norm_rpow_iff (p := 4) (q := 2) hw (by norm_num) (by simp)).mp
      (by simpa only [hdiv, ENNReal.toReal_ofNat, Real.rpow_two] using hsq)
  have hpower : eLpNorm (fun t => ‖w t‖ ^ (2 : ℕ)) 2 μ = eLpNorm w 4 μ ^ (2 : ℕ) := by
    have hmul : (2 : ℝ≥0∞) * ENNReal.ofReal ((2 : ℕ) : ℝ) = 4 := by norm_num
    calc
      _ = eLpNorm (fun t => ‖w t‖ ^ ((2 : ℕ) : ℝ)) 2 μ :=
        congrArg (fun f : T → ℝ => eLpNorm f 2 μ) (funext fun t => (Real.rpow_natCast _ 2).symm)
      _ = eLpNorm w (2 * ENNReal.ofReal ((2 : ℕ) : ℝ)) μ ^ ((2 : ℕ) : ℝ) :=
        eLpNorm_norm_rpow (μ := μ) (p := 2) w (by norm_num)
      _ = _ := by rw [hmul]; exact ENNReal.rpow_natCast _ 2
  have hb := eLpNorm_mono_ae (p := 2) hs
  rw [hpower, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hA, eLpNorm_norm] at hb
  have hfin : ENNReal.ofReal A * eLpNorm z 2 μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz.eLpNorm_lt_top.ne
  refine ⟨h₄, ?_⟩
  simpa only [Lp.norm_toLp, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] using
    ENNReal.toReal_mono hfin hb

/-- A uniform spatial `L²` bound and square-integrable spatial `L⁶` norms
    control the fourth-power time norm of the same spatial `L³` snapshots. -/
theorem exists_memLp_four_of_same_slice_two_six
    {T X E : Type*} [MeasurableSpace T] [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure T} {ν : Measure X}
    (z₂ : T → Lp E 2 ν) (z₃ : T → Lp E 3 ν) (z₆ : T → Lp E 6 ν)
    (h₃ : AEStronglyMeasurable z₃ μ) (h₆ : MemLp z₆ 2 μ)
    (h₂₃ : ∀ᵐ t ∂μ, (z₂ t : X → E) =ᵐ[ν] (z₃ t : X → E))
    (h₃₆ : ∀ᵐ t ∂μ, (z₃ t : X → E) =ᵐ[ν] (z₆ t : X → E))
    {A : ℝ} (hA : 0 ≤ A) (h₂ : ∀ᵐ t ∂μ, ‖z₂ t‖ ≤ A) :
    ∃ h₄ : MemLp z₃ 4 μ, ‖h₄.toLp z₃‖ ^ 2 ≤ A * ‖h₆.toLp z₆‖ := by
  refine exists_memLp_four_norm_sq_le_of_ae_bound h₃ h₆ hA ?_
  filter_upwards [h₂₃, h₃₆, h₂] with t ht₂₃ ht₃₆ ht₂
  exact (norm_lp_three_sq_le_of_ae_same_slice (z₂ t) (z₃ t) (z₆ t) ht₂₃ ht₃₆).trans
    (mul_le_mul_of_nonneg_right ht₂ (norm_nonneg _))

/-- With endpoint Bochner representatives, the cap in the time interpolation
    estimate is the actual essential-supremum norm. -/
theorem exists_memLp_four_of_same_slice_endpoints
    {T X E : Type*} [MeasurableSpace T] [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure T} {ν : Measure X}
    (z₂ : T → Lp E 2 ν) (z₃ : T → Lp E 3 ν) (z₆ : T → Lp E 6 ν)
    (h₂ : MemLp z₂ ∞ μ) (h₃ : AEStronglyMeasurable z₃ μ) (h₆ : MemLp z₆ 2 μ)
    (h₂₃ : ∀ᵐ t ∂μ, (z₂ t : X → E) =ᵐ[ν] (z₃ t : X → E))
    (h₃₆ : ∀ᵐ t ∂μ, (z₃ t : X → E) =ᵐ[ν] (z₆ t : X → E)) :
    ∃ h₄ : MemLp z₃ 4 μ, ‖h₄.toLp z₃‖ ^ 2 ≤ ‖h₂.toLp z₂‖ * ‖h₆.toLp z₆‖ := by
  have hcap : ∀ᵐ t ∂μ, ‖z₂ t‖ ≤ (eLpNorm z₂ ∞ μ).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := z₂) (μ := μ)] with t ht
    rw [← eLpNorm_exponent_top] at ht
    exact (toReal_enorm _).symm.trans_le (ENNReal.toReal_mono h₂.eLpNorm_lt_top.ne ht)
  obtain ⟨h₄, hb⟩ := exists_memLp_four_of_same_slice_two_six z₂ z₃ z₆ h₃ h₆ h₂₃ h₃₆
    ENNReal.toReal_nonneg hcap
  exact ⟨h₄, by simpa only [Lp.norm_toLp] using hb⟩

end NavierStokes
