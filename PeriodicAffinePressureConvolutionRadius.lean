import PeriodicAffineLowOutputCutoff

namespace NavierStokes

/-- One cutoff radius makes the sharpened pressure debit smaller than
    its allocation for a fixed relative input floor and root budget. -/
theorem exists_affineSmoothPressureConvolution_cutoff_radius
    {m A budget tolerance : ℝ} (hm : 0 < m) (hA : 0 ≤ A)
    (hbudget : 0 ≤ budget) (htol : 0 < tolerance) :
    ∃ radius ≥ (1 : ℝ), ∀ {scale M dissipation : ℝ},
      0 < scale → m * scale ≤ M → 0 ≤ dissipation → scale * dissipation ≤ budget →
      (9 * (scale * Real.sqrt scale) * Real.sqrt (20 / M) * (A / radius)) * dissipation ≤ tolerance := by
  let C := 9 * Real.sqrt (20 / m) * A * budget
  let radius := max 1 (C / tolerance)
  have hRadius : 1 ≤ radius := le_max_left _ _
  have hRadiusPos : 0 < radius := zero_lt_one.trans_le hRadius
  refine ⟨radius, hRadius, ?_⟩
  intro scale M dissipation hScale hM hDiss hPay
  have hRatioBound : 20 * scale / M ≤ 20 / m := by
    calc
      _ ≤ 20 * scale / (m * scale) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hScale.le) (mul_pos hm hScale) hM
      _ = _ := by field_simp [hm.ne', hScale.ne']
  have hRatio : Real.sqrt scale * Real.sqrt (20 / M) ≤ Real.sqrt (20 / m) := by
    rw [← Real.sqrt_mul hScale.le, ← mul_div_assoc, mul_comm scale]
    exact Real.sqrt_le_sqrt hRatioBound
  have hcoef : 0 ≤ A / radius := div_nonneg hA hRadiusPos.le
  calc
    _ = (9 * (Real.sqrt scale * Real.sqrt (20 / M)) * (A / radius)) * (scale * dissipation) := by ring
    _ ≤ (9 * Real.sqrt (20 / m) * (A / radius)) * budget :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio (by norm_num)) hcoef)
        hPay (mul_nonneg hScale.le hDiss) (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hcoef)
    _ = C / radius := by dsimp only [C]; ring
    _ ≤ _ := (div_le_iff₀ hRadiusPos).mpr (by
      have h := (div_le_iff₀ htol).mp (le_max_right (1 : ℝ) (C / tolerance))
      simpa only [mul_comm] using h)

end NavierStokes
