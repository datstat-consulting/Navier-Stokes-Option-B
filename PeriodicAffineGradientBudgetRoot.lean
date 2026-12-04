import PeriodicDynamicAffineFiniteGradientBudget

open MeasureTheory Set

namespace NavierStokes

/-- A single root threshold, chosen from the total squared-gradient
    budget, eventually makes the high-source payment impossible. -/
theorem exists_affineGradientBudget_rootThreshold
    {T d C budget : ℝ} (u : Velocity) (hbudget : 0 ≤ budget) (hd : 0 < d) (hC : 0 < C) :
    ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ,
      2 * budget * ∫ z in Ioc 0 T, (cellIntegral 0 (gradientSquared (fun x => u (x, z)))) ^ 2 <
        d ^ 2 * (C * Real.sqrt a) := by
  let B := 2 * budget * ∫ z in Ioc 0 T, (cellIntegral 0 (gradientSquared (fun x => u (x, z)))) ^ 2
  let D := d ^ 2 * C
  let K := B / D + 1
  let Λ := max 1 (K ^ 2)
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hΛ : 1 ≤ Λ := le_max_left _ _
  refine ⟨Λ, hΛ, ?_⟩
  intro a ha
  have ha0 : 0 ≤ a := (zero_le_one.trans hΛ).trans ha
  have hKsq : K ^ 2 ≤ a := (le_max_right 1 (K ^ 2)).trans ha
  have hsqrt : K ≤ Real.sqrt a := (Real.le_sqrt hK.le ha0).mpr hKsq
  have hstrict : B < D * K := by
    dsimp only [K]
    field_simp [hD.ne']
    nlinarith
  have hbound : D * K ≤ d ^ 2 * (C * Real.sqrt a) := by
    have h := mul_le_mul_of_nonneg_left hsqrt hD.le
    simpa only [D, mul_assoc] using h
  exact hstrict.trans_le hbound

end NavierStokes
