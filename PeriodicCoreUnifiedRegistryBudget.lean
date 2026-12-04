import PeriodicCoreFullSourceRegistryBudget

open MeasureTheory Set

namespace NavierStokes

/-- The common source budget includes the two linear tests, exterior tests,
    and core-supported source tests on a window of length at most S. -/
noncomputable def periodicCoreUnifiedRegistryBudget (ν ρ R M S : ℝ) : ℝ :=
  periodicCoreFullSourceRegistryBudget ν ρ R M S +
    2 * Real.sqrt ((R / ρ) ^ 4 * (360 * R)) * Real.sqrt S

theorem periodicCoreUnifiedRegistryBudget_bounds {ν ρ R M S : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) :
    let B := periodicCoreUnifiedRegistryBudget ν ρ R M S
    0 < B ∧ 360 * R * S ≤ B ^ 2 ∧
      (360 * R) * (ν * ρ ^ 2)⁻¹ ^ 2 * (M + 2 * (ν * R ^ 2)) ^ 2 * S ≤ B ^ 2 ∧
      (2 * Real.sqrt ((R / ρ) ^ 4 * (360 * R))) * Real.sqrt S ≤ B := by
  intro B
  let A := periodicCoreFullSourceRegistryBudget ν ρ R M S
  let K := Real.sqrt ((R / ρ) ^ 4 * (360 * R))
  obtain ⟨hA, hExterior, hLinear⟩ := periodicCoreFullSourceRegistryBudget_bounds (ν := ν) (ρ := ρ) (M := M) hR hS
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hroot : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  have hB : B = A + 2 * K * Real.sqrt S := rfl
  have hAB : A ≤ B := by rw [hB]; nlinarith
  have hBpos : 0 < B := hA.trans_le hAB
  have hsq : A ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hA.le hAB 2
  refine ⟨hBpos, hExterior.trans hsq, hLinear.trans hsq, ?_⟩
  rw [hB]
  nlinarith

end NavierStokes
