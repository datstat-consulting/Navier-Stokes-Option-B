import PeriodicAffineSmoothInputCutoffAdjoint
import PeriodicAffinePressureConvolutionRadius
import PeriodicRecurrentResetThreshold

open Set

namespace NavierStokes

/-- On a prefix with a bounded normalized dissipation budget, the two
    input ratios, cutoff radius and low output ratio can be fixed before
    the root scale. Their debits leave at least half of the source charge. -/
theorem exists_smoothHigh_prefix_debit_allocation
    {ν charge C₁ C₂ amp Aχ B budget θ : ℝ} (hν : 0 < ν) (hcharge : 0 < charge)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hAmp : 0 ≤ amp) (hAχ : 0 ≤ Aχ) (hB : 0 ≤ B)
    (hBudget : 0 ≤ budget) (hθ : θ < 1) :
    ∃ A ≥ (1 : ℝ), ∃ m > (0 : ℝ), ∃ radius ≥ (1 : ℝ), ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∃ Λ ≥ (1 : ℝ), ∀ {root scale dissipation : ℝ}, root ≤ scale → Λ ≤ scale →
        0 ≤ dissipation → scale * dissipation ≤ budget →
      let M := m * scale
      let P := ρ * scale
      let input := (scale * amp * (Real.sqrt (C₁ / A) + Real.sqrt (4 * M / scale * C₂))) * dissipation
      let pressure := (9 * (scale * Real.sqrt scale) * Real.sqrt (20 / M) * (Aχ / radius)) * dissipation
      let low := (36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2 * B * Real.sqrt scale) * dissipation
      1 ≤ M ∧ scale ^ θ ≤ M ∧ RecurrentBlockBandExit.heatInputFloor root ≤ M / 16 ∧
      4 * M ≤ A * scale ∧ 1 ≤ P ∧ input + pressure + low ≤ ν * (charge / 2) := by
  let t := ν * charge / 8
  let ε := t / (1 + amp * budget)
  have ht : 0 < t := by dsimp only [t]; positivity
  have hε : 0 < ε := div_pos ht (by positivity)
  obtain ⟨A, hA, m, hm, hm₁, hInputs⟩ := exists_smoothInput_cutoff_ratios h₁ h₂ hε
  obtain ⟨radius, hRadius, hPressure⟩ := exists_affineSmoothPressureConvolution_cutoff_radius hm hAχ hBudget ht
  obtain ⟨ρ, hρ, hLow⟩ := exists_affineLowOutput_cutoff_fraction hm hB hBudget ht
  obtain ⟨Λ₀, hΛ₀, hFloor⟩ := RecurrentBlockBandExit.exists_proportionalInputCutoff_above_chart_and_rootFloor hm hθ
  let Λ := max Λ₀ ρ⁻¹
  have hΛ : 1 ≤ Λ := hΛ₀.trans (le_max_left _ _)
  refine ⟨A, hA, m, hm, radius, hRadius, ρ, hρ, Λ, hΛ, ?_⟩
  intro root scale dissipation hroot hs hD hPay M P input pressure low
  have hsPos : 0 < scale := zero_lt_one.trans_le (hΛ.trans hs)
  obtain ⟨hM, hChart, hRoot⟩ := hFloor hroot ((le_max_left _ _).trans hs)
  obtain ⟨hP, hLow'⟩ := hLow ((le_max_right _ _).trans hs) (show m * scale ≤ M from le_rfl) hD hPay
  have hPress' : pressure ≤ t := hPressure hsPos le_rfl hD hPay
  have hPlateau : 4 * M ≤ A * scale := by
    change 4 * (m * scale) ≤ A * scale
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm₁.trans hA) hsPos.le
  have hIn : input ≤ t := by
    have hEq : 4 * M / scale = 4 * m := by
      dsimp only [M]
      field_simp [hsPos.ne']
    calc
      _ = (amp * (Real.sqrt (C₁ / A) + Real.sqrt (4 * m * C₂))) * (scale * dissipation) := by
        dsimp only [input]
        rw [hEq]
        ring
      _ ≤ (amp * ε) * budget :=
        mul_le_mul (mul_le_mul_of_nonneg_left hInputs hAmp) hPay
          (mul_nonneg hsPos.le hD) (mul_nonneg hAmp hε.le)
      _ ≤ _ := by
        have hd : 0 < 1 + amp * budget := by positivity
        calc
          _ = (amp * budget * t) / (1 + amp * budget) := by dsimp only [ε]; ring
          _ ≤ t := (div_le_iff₀ hd).mpr (by nlinarith only [ht.le])
  refine ⟨hM, hChart, hRoot, hPlateau, hP, ?_⟩
  have : input + pressure + low ≤ 3 * t := by linarith only [hIn, hPress', hLow']
  exact this.trans (by dsimp only [t]; linarith only [mul_nonneg hν.le hcharge.le])

end NavierStokes
