import PeriodicAffineThreeProfileSource

namespace NavierStokes

set_option maxHeartbeats 6000000 in
/-- The separated three-profile source bound without a zero-output term,
    when every interaction output belongs to a zero-free set. -/
theorem norm_sq_finiteAffineSource_le_three_profiles_nonzero
    {M A : ℝ} (hM : 1 ≤ M) (hA : 0 ≤ A)
    (S O : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) (hO : (0 : WaveVector) ∉ O)
    (H : PeriodicSourceIndex → ℂ) (Zout Zconst Zlinear : WaveVector → ℝ)
    (hZout : ∀ k, 0 ≤ Zout k) (hZconst : ∀ k ∈ S, 0 ≤ Zconst k)
    (hZlinear : ∀ k ∈ S, 0 ≤ Zlinear k)
    (hOcover : ∀ z ∈ affineResidualInputPairs M S, z.1.1 + z.2.1 ∈ O)
    (hH : ∀ z ∈ affineResidualInputPairs M S,
      ‖H z‖ ≤ A * Zout (z.1.1 + z.2.1) +
        (Zconst z.2.1 + frequencyMagnitude z.1.1 * Zlinear z.2.1)) :
    ‖finitePeriodicSourceTest 1 (affineResidualInputPairs M S) H‖ ^ 2 ≤
      2 * ((360 * A ^ 2 * ∑ k ∈ O, Zout k ^ 2 / frequencyMagnitude k) +
        2 * (18 * (2 * M) * ∑ k ∈ S, Zconst k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹ +
          18 * (5 * M) ^ 3 * ∑ k ∈ S, Zlinear k ^ 2 * (frequencyMagnitude k ^ 2)⁻¹)) := by
  classical
  let J := affineResidualInputPairs M S
  let Hout (z : PeriodicSourceIndex) : ℂ := (A * Zout (z.1.1 + z.2.1) : ℝ)
  let Hconst (z : PeriodicSourceIndex) : ℂ := (Zconst z.2.1 : ℝ)
  let Hlinear (z : PeriodicSourceIndex) : ℂ := (frequencyMagnitude z.1.1 * Zlinear z.2.1 : ℝ)
  let Hrest (z : PeriodicSourceIndex) : ℂ :=
    (Zconst z.2.1 + frequencyMagnitude z.1.1 * Zlinear z.2.1 : ℝ)
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    obtain ⟨hn, _⟩ := Finset.mem_product.mp hz₁
    obtain ⟨hk, _⟩ := Finset.mem_product.mp hz₂
    exact ⟨(mem_annularCutoffModes.mp hn).1, fun h => hS (h ▸ hk)⟩
  have hk (z : PeriodicSourceIndex) (hz : z ∈ J) : z.2.1 ∈ S := by
    obtain ⟨_, hz₂⟩ := Finset.mem_product.mp hz
    exact (Finset.mem_product.mp hz₂).1
  have hout (z : PeriodicSourceIndex) : ‖Hout z‖ = A * Zout (z.1.1 + z.2.1) := by
    simp only [Hout, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA (hZout _))]
  have hc (z : PeriodicSourceIndex) (hz : z ∈ J) : ‖Hconst z‖ = Zconst z.2.1 := by
    simp only [Hconst, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hZconst _ (hk z hz))]
  have hl (z : PeriodicSourceIndex) (hz : z ∈ J) :
      ‖Hlinear z‖ = frequencyMagnitude z.1.1 * Zlinear z.2.1 := by
    simp only [Hlinear, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (frequencyMagnitude_nonneg _) (hZlinear _ (hk z hz)))]
  have hr (z : PeriodicSourceIndex) (hz : z ∈ J) :
      ‖Hrest z‖ = Zconst z.2.1 + frequencyMagnitude z.1.1 * Zlinear z.2.1 := by
    simp only [Hrest, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (hZconst _ (hk z hz))
        (mul_nonneg (frequencyMagnitude_nonneg _) (hZlinear _ (hk z hz))))]
  have hnonzero := norm_sq_finitePeriodicSourceTest_le_nonderivative_output_profile zero_lt_one
    J O hJ hO Hout Zout hOcover (fun z _ => (hout z).le)
  have hconst := norm_sq_finiteAffineSource_le_second_profile hM (show (0 : ℝ) ≤ 1 by norm_num)
    (show (0 : ℝ) ≤ 0 by norm_num) S hS Hconst Zconst hZconst
    (fun z hz => by simp only [hc z hz, zero_mul, add_zero, one_mul, le_refl])
  have hlinear := norm_sq_finiteAffineSource_le_second_profile hM (show (0 : ℝ) ≤ 0 by norm_num)
    (show (0 : ℝ) ≤ 1 by norm_num) S hS Hlinear Zlinear hZlinear
    (fun z hz => by simp only [hl z hz, one_mul, zero_add, le_refl])
  have hrest := norm_sq_finitePeriodicSourceTest_le_two_parts zero_lt_one J hJ Hrest Hconst Hlinear
    (fun z hz => by rw [hr z hz, hc z hz, hl z hz])
  have hmain := norm_sq_finitePeriodicSourceTest_le_two_parts zero_lt_one J hJ H Hout Hrest
    (fun z hz => by simpa only [hout z, hr z hz] using hH z hz)
  simp only [one_pow, mul_one, one_mul, zero_pow, zero_mul, zero_add, add_zero] at hnonzero hconst hlinear
  linarith

end NavierStokes
