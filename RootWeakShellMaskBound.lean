import RootFiniteMaskContraction
import AffineBesselTime

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol

private theorem norm_rootFourierBand_weight_le
    {s d C : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hC : 0 ≤ C)
    {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hRatio : ∀ ξ, p ξ ≠ 0 → d ≤ C * annularSobolevWeight (-s) ξ) (u : Signal) :
    d * ‖rootFourierBand p hp hb u‖ ≤
      C * ‖rootFourierBand p hp hb (𝓕⁻ (negativeBesselSnapshot s hs u) : Signal)‖ := by
  let v : Signal := 𝓕⁻ (negativeBesselSnapshot s hs u)
  let w := rootFourierBand p hp hb u
  let z := rootFourierBand p hp hb v
  have hV : (𝓕 v : Signal) = negativeBesselSnapshot s hs u :=
    (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply _
  have h : ‖(d : ℂ) • (𝓕 w : Signal)‖ ≤ ‖(C : ℂ) • (𝓕 z : Signal)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    have hv := ae_fourier_rootFourierBand hp hb v
    rw [hV] at hv
    filter_upwards [Lp.coeFn_smul (d : ℂ) (𝓕 w : Signal), Lp.coeFn_smul (C : ℂ) (𝓕 z : Signal),
      ae_fourier_rootFourierBand hp hb u, hv, represents_negativeBesselSnapshot s hs u]
      with ξ hdξ hCξ huξ hvξ hWeight
    change ((d : ℂ) • (𝓕 w : Signal)) ξ = (d : ℂ) • (𝓕 w : Signal) ξ at hdξ
    change ((C : ℂ) • (𝓕 z : Signal)) ξ = (C : ℂ) • (𝓕 z : Signal) ξ at hCξ
    change (𝓕 w : Signal) ξ = (p ξ : ℂ) * (𝓕 u : Signal) ξ at huξ
    change (𝓕 z : Signal) ξ = (p ξ : ℂ) * negativeBesselSnapshot s hs u ξ at hvξ
    change negativeBesselSnapshot s hs u ξ = annularSobolevWeight (-s) ξ • (𝓕 u : Signal) ξ at hWeight
    rw [hdξ, hCξ, huξ, hvξ, hWeight, Complex.real_smul]
    simp only [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd, Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (annularSobolevWeight_pos (-s) ξ).le]
    by_cases hP : p ξ = 0
    · simp [hP]
    · have hh := mul_le_mul_of_nonneg_right (hRatio ξ hP)
        (mul_nonneg (norm_nonneg (p ξ)) (norm_nonneg ((𝓕 u : Signal) ξ)))
      convert hh using 1; ring
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hd, Real.norm_of_nonneg hC,
    Lp.norm_fourier_eq, w, z, v] using h

set_option maxHeartbeats 1450000 in
/-- The weak norm of the finite shell mask is bounded by the within-shell
    weight ratio. The square partition gives a single constant independent
    of the number of shells. -/
theorem norm_negativeBessel_finiteRootChannel_le_of_shellWeights
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (ha₀ : ∀ j z, 0 ≤ a j z)
    {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (d : ι → ℝ) (hd : ∀ j ∈ I, 0 ≤ d j)
    (hHigh : ∀ j ∈ I, ∀ ξ, p j ξ ≠ 0 → annularSobolevWeight (-s) ξ ≤ d j)
    (hLow : ∀ j ∈ I, ∀ ξ, p j ξ ≠ 0 → d j ≤ C * annularSobolevWeight (-s) ξ) (u : Signal) :
    ‖negativeBesselSnapshot s hs (finiteRootChannel I p hp hb ψ hψ a ha hab u)‖ ≤
      C * ‖negativeBesselSnapshot s hs u‖ := by
  let V₀ : Signal := 𝓕⁻ (negativeBesselSnapshot s hs u)
  let u₀ (j : ι) := rootFourierBand (p j) (hp j) (hb j) u
  let T (j : ι) := shortTimeFourierIsometry (ψ j) (hψ j)
  let mass (j : ι) := ∫ η, a j η * ‖T j (u₀ j) η‖ ^ 2
    ∂((volume : Measure V).prod (volume : Measure V))
  let b := annularSobolevWeight (-s)
  let W := finiteRootChannel I p hp hb ψ hψ a ha hab u
  obtain ⟨_, hSum⟩ := weighted_fourier_finiteRootChannel_le I p hp hb hpartition ψ hψ a ha hab ha₀ u b
    (continuous_annularSobolevWeight (-s)).measurable (fun ξ => (annularSobolevWeight_pos (-s) ξ).le) d hd hHigh
  have hNorm : ‖negativeBesselSnapshot s hs W‖ ^ 2 = ∫ ξ, ‖(b ξ : ℂ) * (𝓕 W : Signal) ξ‖ ^ 2 := by
    rw [← integral_sq_norm_lp_eq]
    apply integral_congr_ae
    filter_upwards [represents_negativeBesselSnapshot s hs W] with ξ hξ
    change negativeBesselSnapshot s hs W ξ = b ξ • (𝓕 W : Signal) ξ at hξ
    rw [hξ, Complex.real_smul]
  have hTerm (j : ι) (hj : j ∈ I) : d j ^ 2 * mass j ≤
      C ^ 2 * ‖rootFourierBand (p j) (hp j) (hb j) V₀‖ ^ 2 := by
    have hMass : mass j ≤ ‖u₀ j‖ ^ 2 := by
      rw [show mass j = _ from (antiWick_quadratic (T j) (ha j) (hab j) (u₀ j)).symm]
      let y := shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j) (u₀ j)
      have hy : ‖y‖ ≤ ‖u₀ j‖ := norm_antiWick_apply_le (T j) (ha j) (hab j) (u₀ j)
      let q := ⟪y, u₀ j⟫_ℂ
      change q.re ≤ ‖u₀ j‖ ^ 2
      calc
        _ ≤ ‖q‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ ‖y‖ * ‖u₀ j‖ := norm_inner_le_norm _ _
        _ ≤ _ := (mul_le_mul_of_nonneg_right hy (norm_nonneg _)).trans_eq (sq _).symm
    have h := norm_rootFourierBand_weight_le hs (hd j hj) hC (hp j) (hb j) (hLow j hj) u
    refine (mul_le_mul_of_nonneg_left hMass (sq_nonneg _)).trans ?_
    simpa only [mul_pow, u₀] using pow_le_pow_left₀ (mul_nonneg (hd j hj) (norm_nonneg _)) h 2
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  calc
    ‖negativeBesselSnapshot s hs W‖ ^ 2 ≤ ∑ j ∈ I, d j ^ 2 * mass j := hNorm.trans_le hSum
    _ ≤ ∑ j ∈ I, C ^ 2 * ‖rootFourierBand (p j) (hp j) (hb j) V₀‖ ^ 2 := Finset.sum_le_sum hTerm
    _ ≤ (C * ‖negativeBesselSnapshot s hs u‖) ^ 2 := by
      have hV : ‖V₀‖ = ‖negativeBesselSnapshot s hs u‖ :=
        (Lp.fourierTransformₗᵢ V ℂ).symm.norm_map _
      rw [← Finset.mul_sum, mul_pow, ← hV]
      exact mul_le_mul_of_nonneg_left (sum_norm_sq_rootFourierBand_le I p hp hb hpartition V₀) (sq_nonneg C)

end NavierStokes
