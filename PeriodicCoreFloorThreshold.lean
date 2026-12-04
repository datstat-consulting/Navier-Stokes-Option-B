import PeriodicCoreStrictRegistry

namespace NavierStokes

/-- At sufficiently large root scale, the annular core floor lies above
    the heat-input floor used by the fixed first-hit registry. -/
theorem exists_core_above_heatInputFloor {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
      RecurrentBlockBandExit.heatInputFloor scale ≤ ρ * scale / 16 := by
  let c := 16 * ρ
  have hc : 0 < c := by dsimp only [c]; positivity
  let Λ := max 1 (c⁻¹ ^ 2)
  refine ⟨Λ, le_max_left _ _, ?_⟩
  intro scale hscale
  have hscale₁ : 1 ≤ scale := (le_max_left _ _).trans hscale
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale₁
  have hroot : c⁻¹ ≤ Real.sqrt scale := by
    have h := Real.sqrt_le_sqrt ((le_max_right (1 : ℝ) (c⁻¹ ^ 2)).trans hscale)
    rwa [Real.sqrt_sq (inv_pos.mpr hc).le] at h
  have hroot₀ : 0 ≤ Real.sqrt scale := Real.sqrt_nonneg _
  have hrootSq : (Real.sqrt scale) ^ 2 = scale := Real.sq_sqrt hscale₀.le
  have hunit : 1 ≤ c * Real.sqrt scale := by
    have h := mul_le_mul_of_nonneg_left hroot hc.le
    simpa only [mul_inv_cancel₀ hc.ne'] using h
  have hprod := mul_le_mul_of_nonneg_right hunit hroot₀
  have hρrootSq : ρ * (Real.sqrt scale) ^ 2 = ρ * scale := congrArg (ρ * ·) hrootSq
  dsimp only [RecurrentBlockBandExit.heatInputFloor, c] at hprod ⊢
  nlinarith [hρrootSq]

end NavierStokes
