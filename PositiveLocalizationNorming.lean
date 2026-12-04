import AntiWick

open MeasureTheory
open scoped InnerProductSpace

namespace NavierStokes

/-- A positive localization with a quadratic lower bound has a unit
    norming test in its actual range. A prescribed subspace containing the
    localized vector also contains the test. -/
theorem exists_positiveLocalization_norming_test
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : H →L[ℂ] H) (E : Submodule ℂ H) (f : H) {δ : ℝ} (hδ : 0 < δ)
    (hE : Q f ∈ E) (hquad : ‖Q f‖ ^ 2 ≤ (⟪Q f, f⟫_ℂ).re)
    (hcharge : δ ^ 2 ≤ (⟪Q f, f⟫_ℂ).re) :
    ∃ φ : H, φ ∈ E ∧ (∃ g : H, Q g = φ) ∧ ‖φ‖ = 1 ∧ δ ≤ (⟪φ, f⟫_ℂ).re := by
  let b := ‖Q f‖
  have hb : 0 < b := by
    by_contra h
    have hb0 : b = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have hQ0 : Q f = 0 := norm_eq_zero.mp hb0
    rw [hQ0, inner_zero_left, Complex.zero_re] at hcharge
    exact (sq_pos_of_pos hδ).not_ge hcharge
  let φ : H := ((b⁻¹ : ℝ) : ℂ) • Q f
  have hφE : φ ∈ E := E.smul_mem _ hE
  have hφrange : ∃ g : H, Q g = φ := by
    refine ⟨((b⁻¹ : ℝ) : ℂ) • f, ?_⟩
    simp only [map_smul, φ]
  have hφnorm : ‖φ‖ = 1 := by
    dsimp only [φ]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
    change b⁻¹ * b = 1
    exact inv_mul_cancel₀ hb.ne'
  have hpair : (⟪φ, f⟫_ℂ).re = b⁻¹ * (⟪Q f, f⟫_ℂ).re := by
    dsimp only [φ]
    simp only [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hproduct : δ * b ≤ (⟪Q f, f⟫_ℂ).re := by
    have hquad' : b ^ 2 ≤ (⟪Q f, f⟫_ℂ).re := hquad
    nlinarith [sq_nonneg (δ - b)]
  refine ⟨φ, hφE, hφrange, hφnorm, ?_⟩
  rw [hpair]
  have h := (le_div_iff₀ hb).mpr (by simpa only [mul_comm] using hproduct)
  simpa only [div_eq_mul_inv, mul_comm] using h

/-- A positive anti-Wick localization supplies the same unit test without
    loss of its quadratic threshold. -/
theorem exists_antiWick_norming_test
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {μ : Measure X} (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ)
    {a : X → ℝ} (ha : Measurable a) (hb : ∀ x, |a x| ≤ 1) (hpos : ∀ x, 0 ≤ a x)
    (E : Submodule ℂ H) (f : H) {δ : ℝ} (hδ : 0 < δ)
    (hE : antiWick V a ha hb f ∈ E)
    (hcharge : δ ^ 2 ≤ (⟪antiWick V a ha hb f, f⟫_ℂ).re) :
    ∃ φ : H, φ ∈ E ∧ (∃ g : H, antiWick V a ha hb g = φ) ∧ ‖φ‖ = 1 ∧ δ ≤ (⟪φ, f⟫_ℂ).re :=
  exists_positiveLocalization_norming_test (antiWick V a ha hb) E f hδ hE
    (norm_sq_antiWick_le_quadratic V ha hb hpos f) hcharge

end NavierStokes
