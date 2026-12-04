import RootParabolicTimeNorm

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- The low and high force estimates on child time give two separate
    contributions to the norm on the root time cylinder. -/
theorem exists_memLp_parabolic_timeNorm_two_terms_bound_on_Icc
    {H1 H2 K : Type*} [NormedAddCommGroup H1] [NormedAddCommGroup H2] [NormedAddCommGroup K]
    {q C1 C2 : ℝ} (hq : 0 < q) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (origin a b : ℝ) (child₁ : ℝ → H1) (child₂ : ℝ → H2) (root : ℝ → K) :
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν := (volume : Measure ℝ).restrict (Icc (q ^ 2 * (a - origin)) (q ^ 2 * (b - origin)))
    ∀ (h₁ : MemLp child₁ (4 / 3) ν) (h₂ : MemLp child₂ (4 / 3) ν),
    AEStronglyMeasurable root μ →
    (∀ᵐ t ∂μ, ‖root t‖ ≤ q ^ (3 / 2 : ℝ) *
      (C1 * ‖child₁ (q ^ 2 * (t - origin))‖ + C2 * ‖child₂ (q ^ 2 * (t - origin))‖)) →
    ∃ hr : MemLp root (4 / 3) μ,
      ‖hr.toLp root‖ ≤ C1 * ‖h₁.toLp child₁‖ + C2 * ‖h₂.toLp child₂‖ := by
  intro μ ν h₁ h₂ hm hp
  let f (t : ℝ) := C1 * ‖child₁ t‖
  let g (t : ℝ) := C2 * ‖child₂ t‖
  let d (t : ℝ) := f t + g t
  have hf : MemLp f (4 / 3) ν := h₁.norm.const_smul C1
  have hg : MemLp g (4 / 3) ν := h₂.norm.const_smul C2
  have hd : MemLp d (4 / 3) ν := hf.add hg
  have hd₀ (t : ℝ) : 0 ≤ d t :=
    add_nonneg (mul_nonneg hC1 (norm_nonneg _)) (mul_nonneg hC2 (norm_nonneg _))
  have hpoint : ∀ᵐ t ∂μ, ‖root t‖ ≤ q ^ (3 / 2 : ℝ) * 1 * ‖d (q ^ 2 * (t - origin))‖ := by
    filter_upwards [hp] with t ht
    simpa only [mul_one, Real.norm_of_nonneg (hd₀ _), d, f, g] using ht
  have hpow : Integrable (fun t => ‖d t‖ ^ (4 / 3 : ℝ)) ν := by
    have hd' := hd.integrable_norm_rpow (by norm_num : (4 / 3 : ℝ≥0∞) ≠ 0)
      (by finiteness : (4 / 3 : ℝ≥0∞) ≠ ⊤)
    simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using hd'
  obtain ⟨hD, hr, hb⟩ := exists_memLp_parabolic_timeNorm_bound_on_Icc hq zero_le_one origin a b d root
    hd.aestronglyMeasurable hm hpow hpoint
  refine ⟨hr, ?_⟩
  rw [one_mul] at hb
  refine hb.trans ?_
  have hadd : hD.toLp d = hf.toLp f + hg.toLp g := MemLp.toLp_add hf hg
  have hnf : ‖hf.toLp f‖ = C1 * ‖h₁.toLp child₁‖ := by
    rw [Lp.norm_toLp, show f = C1 • (fun t => ‖child₁ t‖) from rfl, eLpNorm_const_smul,
      ← ofReal_norm, Real.norm_of_nonneg hC1, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC1,
      eLpNorm_norm, Lp.norm_toLp]
  have hng : ‖hg.toLp g‖ = C2 * ‖h₂.toLp child₂‖ := by
    rw [Lp.norm_toLp, show g = C2 • (fun t => ‖child₂ t‖) from rfl, eLpNorm_const_smul,
      ← ofReal_norm, Real.norm_of_nonneg hC2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC2,
      eLpNorm_norm, Lp.norm_toLp]
  rw [hadd, ← hnf, ← hng]
  exact norm_add_le _ _

end NavierStokes
