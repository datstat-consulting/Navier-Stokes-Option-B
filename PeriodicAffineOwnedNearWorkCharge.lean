import PeriodicConvectionAnalysisBoxCollarTail

open MeasureTheory Set

namespace NavierStokes

private theorem signed_nearWork_charge {k work pressure full near charge pressureDebit nearDebit : ℝ}
    (hk : 0 < k) (hExact : work + k * pressure = -(k * full))
    (hCharge : k * charge ≤ |work|) (hPressure : |pressure| ≤ pressureDebit)
    (hNear : |full - near| ≤ nearDebit) :
    k * (charge - pressureDebit - nearDebit) ≤ |k * near| ∧
      (0 ≤ work → k * (charge - pressureDebit - nearDebit) ≤ -(k * near)) ∧
      (work ≤ 0 → k * (charge - pressureDebit - nearDebit) ≤ k * near) := by
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hPressure
  obtain ⟨hn₁, hn₂⟩ := abs_le.mp hNear
  have hpos (hw : 0 ≤ work) : k * (charge - pressureDebit - nearDebit) ≤ -(k * near) := by
    rw [abs_of_nonneg hw] at hCharge
    have hp := mul_le_mul_of_nonneg_left hp₁ hk.le
    have hn := mul_le_mul_of_nonneg_left hn₁ hk.le
    linarith only [hCharge, hExact, hp, hn]
  have hneg (hw : work ≤ 0) : k * (charge - pressureDebit - nearDebit) ≤ k * near := by
    rw [abs_of_nonpos hw] at hCharge
    have hp := mul_le_mul_of_nonneg_left hp₂ hk.le
    have hn := mul_le_mul_of_nonneg_left hn₂ hk.le
    linarith only [hCharge, hExact, hp, hn]
  refine ⟨?_, hpos, hneg⟩
  rcases le_total 0 work with h | h
  · exact (hpos h).trans (neg_le_abs _)
  · exact (hneg h).trans (le_abs_self _)

/-- The retained physical charge pays the pressure and low-output work
    before reaching the signed high receiver. -/
theorem smoothHigh_work_charge {k work pressure low high charge pressureDebit lowDebit : ℝ}
    (hk : 0 < k) (hExact : work + k * (pressure + low) = -(k * high))
    (hCharge : k * charge ≤ |work|) (hPressure : |pressure| ≤ pressureDebit)
    (hLow : |low| ≤ lowDebit) :
    charge - pressureDebit - lowDebit ≤ |high| ∧
      (0 ≤ work → charge - pressureDebit - lowDebit ≤ -high) ∧
      (work ≤ 0 → charge - pressureDebit - lowDebit ≤ high) := by
  have hDebt := (abs_add_le pressure low).trans (add_le_add hPressure hLow)
  obtain ⟨hAbs, hPos, hNeg⟩ := signed_nearWork_charge hk hExact hCharge hDebt
    (show |high - high| ≤ 0 by simp)
  simp only [sub_zero, ← sub_sub, abs_mul, abs_of_pos hk, ← mul_neg] at hAbs hPos hNeg
  exact ⟨le_of_mul_le_mul_left hAbs hk, fun hw => le_of_mul_le_mul_left (hPos hw) hk,
    fun hw => le_of_mul_le_mul_left (hNeg hw) hk⟩

/-- The discarded input work, selected pressure and low output are paid
    before the high prefix is used to select a parent. -/
theorem retained_smoothHigh_work_charge
    {k original retained pressure low high charge inputDebit pressureDebit lowDebit : ℝ}
    (hk : 0 < k) (hExact : retained + k * (pressure + low) = -(k * high))
    (hCharge : k * charge ≤ |original|) (hInput : |original - retained| ≤ k * inputDebit)
    (hPressure : |pressure| ≤ pressureDebit) (hLow : |low| ≤ lowDebit) :
    charge - inputDebit - pressureDebit - lowDebit ≤ |high| := by
  have hTriangle : |original| ≤ |original - retained| + |retained| := by
    simpa only [sub_add_cancel] using abs_add_le (original - retained) retained
  have hRetained : k * (charge - inputDebit) ≤ |retained| := by
    rw [mul_sub]
    linarith only [hCharge, hTriangle, hInput]
  exact (smoothHigh_work_charge hk hExact hRetained hPressure hLow).1

/-- A debit allocation in physical dissipation units leaves half of the
    original charge after the common normalization is cancelled. -/
theorem retained_smoothHigh_halfCharge_of_dissipation_debits
    {ν k original retained pressure low high charge inputDebit pressureDebit lowDebit : ℝ}
    (hν : 0 < ν) (hk : 0 < k) (hExact : retained + k * (pressure + low) = -(k * high))
    (hCharge : k * charge ≤ |original|) (hInput : ν * |original - retained| ≤ k * inputDebit)
    (hPressure : ν * |pressure| ≤ pressureDebit) (hLow : ν * |low| ≤ lowDebit)
    (hPay : inputDebit + pressureDebit + lowDebit ≤ ν * (charge / 2)) : charge / 2 ≤ |high| := by
  have hInput' : |original - retained| ≤ k * (inputDebit / ν) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hν).mpr (by simpa only [mul_comm ν] using hInput)
  have hPressure' : |pressure| ≤ pressureDebit / ν := (le_div_iff₀ hν).mpr (by simpa only [mul_comm] using hPressure)
  have hLow' : |low| ≤ lowDebit / ν := (le_div_iff₀ hν).mpr (by simpa only [mul_comm] using hLow)
  have hRemaining := retained_smoothHigh_work_charge hk hExact hCharge hInput' hPressure' hLow'
  have hPay' : inputDebit / ν + pressureDebit / ν + lowDebit / ν ≤ charge / 2 := by
    rw [← add_div, ← add_div]
    exact (div_le_iff₀ hν).mpr (by simpa only [mul_comm] using hPay)
  linarith only [hRemaining, hPay']

/-- The retained physical charge bounds the signed near-triple work on
    the same prefix after the selected pressure and transition debits.
    The sign of the original work also determines the signed lower bound. -/
theorem owned_nearConvection_work_charge
    {s t k charge pressureDebit nearDebit L : ℝ} (hk : 0 < k)
    (clock owning : ℝ → ℝ) (pressure : ℝ → ℂ)
    (J : Finset ℕ) (f : ℝ → Fin 3 → Fin 3 → PeriodicMeanZeroL2) :
    let work := ∫ x in Ioc (clock s) (clock t), owning x
    let p := ∫ τ in Ioc s t, (pressure τ).re
    let full := ∫ τ in Ioc s t, (periodicDyadicConvectionAnalysisSum J (f τ) (fun _ _ _ _ => 1)).re
    let near := ∫ τ in Ioc s t, (periodicDyadicConvectionAnalysisSum J (f τ)
      (periodicDyadicConvectionNearSelector L (fun _ _ _ _ => 1))).re
    work + k * p = -(k * full) →
    k * charge ≤ |work| →
    |p| ≤ pressureDebit →
    |full - near| ≤ nearDebit →
    k * (charge - pressureDebit - nearDebit) ≤ |k * near| ∧
      (0 ≤ work → k * (charge - pressureDebit - nearDebit) ≤ -(k * near)) ∧
      (work ≤ 0 → k * (charge - pressureDebit - nearDebit) ≤ k * near) := by
  intro work p full near hExact hCharge hPressure hNear
  exact signed_nearWork_charge hk hExact hCharge hPressure hNear

/-- The signed near work of the complementary smooth high receiver
    carries the original physical charge after all three debits. -/
theorem owned_smoothHigh_nearConvection_work_charge
    {s t k charge pressureDebit lowDebit nearDebit L : ℝ} (hk : 0 < k)
    (clock owning : ℝ → ℝ) (pressure : ℝ → ℂ) (lowWork : ℝ → ℝ)
    (J : Finset ℕ) (f : ℝ → Fin 3 → Fin 3 → PeriodicMeanZeroL2) :
    let work := ∫ x in Ioc (clock s) (clock t), owning x
    let p := ∫ τ in Ioc s t, (pressure τ).re
    let low := ∫ τ in Ioc s t, lowWork τ
    let full := ∫ τ in Ioc s t, (periodicDyadicConvectionAnalysisSum J (f τ) (fun _ _ _ _ => 1)).re
    let near := ∫ τ in Ioc s t, (periodicDyadicConvectionAnalysisSum J (f τ)
      (periodicDyadicConvectionNearSelector L (fun _ _ _ _ => 1))).re
    work + k * (p + low) = -(k * full) →
    k * charge ≤ |work| →
    |p| ≤ pressureDebit →
    |low| ≤ lowDebit →
    |full - near| ≤ nearDebit →
    k * (charge - pressureDebit - lowDebit - nearDebit) ≤ |k * near| ∧
      (0 ≤ work → k * (charge - pressureDebit - lowDebit - nearDebit) ≤ -(k * near)) ∧
      (work ≤ 0 → k * (charge - pressureDebit - lowDebit - nearDebit) ≤ k * near) := by
  intro work p low full near hExact hCharge hPressure hLow hNear
  have hCombined : |p + low| ≤ pressureDebit + lowDebit :=
    (abs_add_le p low).trans (add_le_add hPressure hLow)
  have h := signed_nearWork_charge hk hExact hCharge hCombined hNear
  rwa [← sub_sub] at h

#print axioms owned_nearConvection_work_charge
#print axioms owned_smoothHigh_nearConvection_work_charge

end NavierStokes
