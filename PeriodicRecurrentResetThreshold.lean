import PeriodicRecurrentRegeneratedHull

open MeasureTheory Set

namespace NavierStokes

/-- A root-scale threshold fixed by the solution, regular reset, and
    terminal detector, before a recurrent block or hull is selected. -/
noncomputable def SolvesOn.recurrentResetThreshold
    {T ν r : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T) (terminal : ℝ) : ℝ :=
  max 1 (8 * Classical.choose (RecurrentBlockBandExit.exists_regeneratedHull_reset_tail (hu := hu) hr) / terminal)

theorem SolvesOn.recurrentResetThreshold_ge_one
    {T ν r : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T) (terminal : ℝ) :
    1 ≤ hu.recurrentResetThreshold hr terminal := le_max_left _ _

/-- Above the reset threshold, the high-frequency reset energy fits the
    detector allowance for every admissible recurrent floor. -/
theorem SolvesOn.recurrent_reset_energy_of_large_root
    {T ν r terminal scale floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T) (hterminal : 0 < terminal)
    (hscale : hu.recurrentResetThreshold hr terminal ≤ scale)
    (hfloor : RecurrentBlockBandExit.heatInputFloor scale / 4 ≤ floor) :
    scale * highVelocityEnergy (fun x => u (x, r))
      (min floor (RecurrentBlockBandExit.heatInputFloor scale / 4) / 2) ≤ terminal / 8 := by
  let C := Classical.choose (RecurrentBlockBandExit.exists_regeneratedHull_reset_tail (hu := hu) hr)
  have hC := Classical.choose_spec (RecurrentBlockBandExit.exists_regeneratedHull_reset_tail (hu := hu) hr)
  have hscale₁ : 1 ≤ scale := (hu.recurrentResetThreshold_ge_one hr terminal).trans hscale
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale₁
  have hthreshold : 8 * C / terminal ≤ scale := (le_max_right _ _).trans hscale
  have hmul : 8 * C ≤ scale * terminal := (div_le_iff₀ hterminal).mp hthreshold
  have hsmall : C / scale ≤ terminal / 8 := by
    apply (div_le_iff₀ hscale₀).mpr
    nlinarith only [hmul]
  exact (hC.2 hscale₁ hfloor).trans hsmall

/-- The manuscript's power-law recurrent floor meets the heat-input floor. -/
theorem RecurrentBlockBandExit.heatInputFloor_div_four_le_power_floor
    {scale θ : ℝ} (hscale : 1 ≤ scale) (hθ : (1 / 2 : ℝ) ≤ θ) :
    heatInputFloor scale / 4 ≤ scale ^ θ / 4 := by
  have hroot : Real.sqrt scale ≤ scale ^ θ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hscale hθ
  have hroot0 : 0 ≤ Real.sqrt scale := Real.sqrt_nonneg _
  dsimp only [heatInputFloor]
  linarith

/-- A fixed proportional lower input cutoff puts every retained annular
    parent above the heat-input floor once the root scale is large enough. -/
theorem RecurrentBlockBandExit.heatInputFloor_le_proportional_cutoff
    {ratio scale : ℝ} (hratio : 0 < ratio)
    (hscale : (1 / (16 * ratio)) ^ 2 ≤ scale) :
    heatInputFloor scale ≤ (ratio * scale) / 16 := by
  have hscale₀ : 0 ≤ scale := (sq_nonneg _).trans hscale
  have hden : 0 < 16 * ratio := by positivity
  have hroot : 1 / (16 * ratio) ≤ Real.sqrt scale :=
    (Real.le_sqrt (div_nonneg zero_le_one hden.le) hscale₀).mpr hscale
  have hgain : 1 ≤ Real.sqrt scale * (16 * ratio) := (div_le_iff₀ hden).mp hroot
  have hbound := mul_le_mul_of_nonneg_right hgain (Real.sqrt_nonneg scale)
  have hs : Real.sqrt scale ^ 2 = scale := Real.sq_sqrt hscale₀
  have hprod : Real.sqrt scale * (16 * ratio) * Real.sqrt scale = 16 * ratio * scale := by
    calc
      _ = (16 * ratio) * (Real.sqrt scale ^ 2) := by ring
      _ = _ := by rw [hs]
  rw [one_mul, hprod] at hbound
  dsimp only [heatInputFloor]
  nlinarith only [hbound]

/-- For a future-minimum root the same lower input cutoff clears the
    root's floor on every later vertex whose scale meets the threshold. -/
theorem RecurrentBlockBandExit.heatInputFloor_root_le_proportional_cutoff
    {ratio rootScale scale : ℝ} (hratio : 0 < ratio) (hroot : rootScale ≤ scale)
    (hscale : (1 / (16 * ratio)) ^ 2 ≤ scale) :
    heatInputFloor rootScale ≤ (ratio * scale) / 16 := by
  have hfloor : heatInputFloor rootScale ≤ heatInputFloor scale := by
    dsimp only [heatInputFloor]
    gcongr
  exact hfloor.trans (heatInputFloor_le_proportional_cutoff hratio hscale)

/-- Above one root threshold a proportional smooth floor covers the
    power-law advector cutoff and clears the heat floor of every
    preceding future-minimum root. -/
theorem RecurrentBlockBandExit.exists_proportionalInputCutoff_above_chart_and_rootFloor
    {m θ : ℝ} (hm : 0 < m) (hθ : θ < 1) :
    ∃ Λ ≥ (1 : ℝ), ∀ {root scale : ℝ}, root ≤ scale → Λ ≤ scale →
      1 ≤ m * scale ∧ scale ^ θ ≤ m * scale ∧ heatInputFloor root ≤ (m * scale) / 16 := by
  let P := (m⁻¹) ^ ((1 - θ)⁻¹)
  let Q := (1 / (16 * m)) ^ 2
  let Λ := max 1 (max m⁻¹ (max P Q))
  have hΛ : 1 ≤ Λ := le_max_left _ _
  refine ⟨Λ, hΛ, ?_⟩
  intro root scale hroot hs
  have hscale : 0 < scale := zero_lt_one.trans_le (hΛ.trans hs)
  have h₁ : m⁻¹ ≤ scale := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hP : P ≤ scale := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
  have hQ : Q ≤ scale := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
  have hExp : 0 < 1 - θ := sub_pos.mpr hθ
  have hrpow : m⁻¹ ≤ scale ^ (1 - θ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hm.le) _) hP hExp.le
    change ((m⁻¹) ^ ((1 - θ)⁻¹)) ^ (1 - θ) ≤ scale ^ (1 - θ) at h
    rwa [← Real.rpow_mul (inv_nonneg.mpr hm.le), inv_mul_cancel₀ hExp.ne', Real.rpow_one] at h
  refine ⟨?_, ?_, heatInputFloor_root_le_proportional_cutoff hm hroot hQ⟩
  · simpa only [mul_inv_cancel₀ hm.ne'] using mul_le_mul_of_nonneg_left h₁ hm.le
  · calc
      _ = m * (scale ^ θ * m⁻¹) := by field_simp [hm.ne']
      _ ≤ m * (scale ^ θ * scale ^ (1 - θ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hscale.le _)) hm.le
      _ = _ := by rw [← Real.rpow_add hscale, show θ + (1 - θ) = 1 by ring, Real.rpow_one]

end NavierStokes
