import AffineCutoffDriftDivergence

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 5000000 in
/-- A localized divergence-free field has the original amplitude bound,
    and its divergence is controlled by the cutoff-gradient boundary term. -/
theorem schwartzCutoffDrift_bounds_of_divergence_free
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (ρ : V → V) (hρ : ContDiff ℝ ∞ ρ)
    (hdiv : ∀ x, ∑ i : Fin 3,
      fderiv ℝ (fun y => ρ y i) x (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hχ₁ : ∀ x, |χ x| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ x, |fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K)
    (hρ₀ : ∀ x ∈ tsupport χ, ∀ i : Fin 3, |ρ x i| ≤ M) :
    let q := schwartzCutoffDrift χ hχ hc ρ hρ
    (∀ i x, |q i x| ≤ M) ∧ (∀ x, |schwartzDriftDivergence q x| ≤ 3 * (M * K)) := by
  intro q
  constructor
  · intro i x
    change |χ x * ρ x i| ≤ M
    rw [abs_mul]
    by_cases hx : x ∈ tsupport χ
    · exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ x)).trans (hρ₀ x hx i)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, zero_mul]
      exact hM
  · intro x
    rw [schwartzCutoffDrift_divergence_of_divergence_free χ hχ hc ρ hρ hdiv x]
    calc
      _ ≤ ∑ i : Fin 3, |ρ x i * fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, M * K := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hx : x ∈ tsupport χ
        · rw [abs_mul]
          exact mul_le_mul (hρ₀ x hx i) (hχ' i x) (abs_nonneg _) hM
        · rw [fderiv_of_notMem_tsupport ℝ hx]
          simp only [ContinuousLinearMap.zero_apply, mul_zero, abs_zero]
          exact mul_nonneg hM hK
      _ = _ := by simp [nsmul_eq_mul]

end NavierStokes
