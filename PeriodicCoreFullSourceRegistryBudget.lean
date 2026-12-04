import PeriodicUnrestrictedL2SourceCoverage

open MeasureTheory Set

namespace NavierStokes

/-- A single budget covers both exterior source tests and the forced
    adjoint tests for the linear residuals. -/
noncomputable def periodicCoreFullSourceRegistryBudget (ν ρ R M S : ℝ) : ℝ :=
  1 + Real.sqrt (360 * R * S) +
    Real.sqrt ((360 * R) * (ν * ρ ^ 2)⁻¹ ^ 2 * (M + 2 * (ν * R ^ 2)) ^ 2 * S)

theorem periodicCoreFullSourceRegistryBudget_bounds {ν ρ R M S : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) :
    let B := periodicCoreFullSourceRegistryBudget ν ρ R M S
    0 < B ∧ 360 * R * S ≤ B ^ 2 ∧
      (360 * R) * (ν * ρ ^ 2)⁻¹ ^ 2 * (M + 2 * (ν * R ^ 2)) ^ 2 * S ≤ B ^ 2 := by
  intro B
  let A := 360 * R * S
  let C := (360 * R) * (ν * ρ ^ 2)⁻¹ ^ 2 * (M + 2 * (ν * R ^ 2)) ^ 2 * S
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hAroot : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  have hCroot : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
  have hB : B = 1 + Real.sqrt A + Real.sqrt C := rfl
  have hpos : 0 < B := by rw [hB]; linarith
  have hleA : Real.sqrt A ≤ B := by rw [hB]; linarith
  have hleC : Real.sqrt C ≤ B := by rw [hB]; linarith
  refine ⟨hpos, ?_, ?_⟩
  · change A ≤ B ^ 2
    exact (Real.sq_sqrt hA).symm.le.trans (pow_le_pow_left₀ hAroot hleA 2)
  · change C ≤ B ^ 2
    exact (Real.sq_sqrt hC).symm.le.trans (pow_le_pow_left₀ hCroot hleC 2)

/-- The common registry is chosen from the regular prefix and fixed
    parameters before the residual detector and crossing window. -/
theorem SolvesOn.exists_periodicCoreFullSourceRegistry
    {T ν s charge ρ R M S : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hs : s < T)
    (hcharge : 0 < charge) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    let B := periodicCoreFullSourceRegistryBudget ν ρ R M S
    0 < B ∧ 360 * R * S ≤ B ^ 2 ∧
      (360 * R) * (ν * ρ ^ 2)⁻¹ ^ 2 * (M + 2 * (ν * R ^ 2)) ^ 2 * S ≤ B ^ 2 ∧
      ∃ J : Finset OwnershipSpatialSourceIndex, UnrestrictedPhysicalL2SourceCoverage hu s charge B J := by
  intro B
  obtain ⟨hB, hExterior, hLinear⟩ := periodicCoreFullSourceRegistryBudget_bounds (ν := ν) (ρ := ρ) (M := M) hR hS
  exact ⟨hB, hExterior, hLinear, hu.exists_unrestrictedPhysicalL2SourceCoverage hs hcharge hB⟩

end NavierStokes
