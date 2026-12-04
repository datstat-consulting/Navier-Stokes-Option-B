import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set

namespace NavierStokes

/-- A fixed output fraction makes the low-output debit smaller than
    the allotted charge when the physical dissipation times the
    normalization frequency is bounded on the same owned interval. -/
theorem exists_affineLowOutput_cutoff_fraction
    {m B budget tolerance : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hbudget : 0 ≤ budget) (htol : 0 < tolerance) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ {scale M D : ℝ}, ρ⁻¹ ≤ scale → m * scale ≤ M →
      0 ≤ D → scale * D ≤ budget →
      1 ≤ ρ * scale ∧
        (36 * (ρ * scale) * Real.sqrt ((5 * (ρ * scale)) ^ 3) * M⁻¹ ^ 2 * B * Real.sqrt scale) * D ≤
          tolerance := by
  let C := (36 * Real.sqrt ((5 : ℝ) ^ 3) * m⁻¹ ^ 2 * B) * budget
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let ρ := min (1 / 2 : ℝ) (tolerance / (1 + C))
  have hd : 0 < 1 + C := by positivity
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos htol hd)
  have hρ₁ : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hρtol : ρ ≤ tolerance / (1 + C) := min_le_right _ _
  refine ⟨ρ, ⟨hρ, hρ₁⟩, ?_⟩
  intro scale M D hsmall hM hD hpay
  have hscale : 0 < scale := (inv_pos.mpr hρ).trans_le hsmall
  have hms : 0 < m * scale := mul_pos hm hscale
  have hM' : 0 < M := hms.trans_le hM
  have hP : 1 ≤ ρ * scale := by
    simpa only [mul_inv_cancel₀ hρ.ne'] using mul_le_mul_of_nonneg_left hsmall hρ.le
  refine ⟨hP, ?_⟩
  have hinv : M⁻¹ ^ 2 ≤ (m * scale)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hM'.le) ((inv_le_inv₀ hM' hms).mpr hM) 2
  have hsqrt : Real.sqrt ((5 * (ρ * scale)) ^ 3) =
      (Real.sqrt ((5 : ℝ) ^ 3) * Real.sqrt (ρ ^ 3)) * Real.sqrt (scale ^ 3) := by
    rw [show (5 * (ρ * scale)) ^ 3 = ((5 : ℝ) ^ 3 * ρ ^ 3) * scale ^ 3 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ (5 : ℝ) ^ 3 * ρ ^ 3), Real.sqrt_mul (by positivity : 0 ≤ (5 : ℝ) ^ 3)]
  have hscaleSq : Real.sqrt (scale ^ 3) * Real.sqrt scale = scale ^ 2 := by
    rw [← Real.sqrt_mul (pow_nonneg hscale.le _), show scale ^ 3 * scale = (scale ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hρsqrt : Real.sqrt (ρ ^ 3) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by simpa only [one_pow] using pow_le_pow_left₀ hρ.le hρ₁.le 3)
  calc
    _ ≤ (36 * (ρ * scale) * Real.sqrt ((5 * (ρ * scale)) ^ 3) *
        (m * scale)⁻¹ ^ 2 * B * Real.sqrt scale) * D := by gcongr
    _ = (36 * Real.sqrt ((5 : ℝ) ^ 3) * m⁻¹ ^ 2 * B) *
          (ρ * Real.sqrt (ρ ^ 3) * (scale * D)) := by
      rw [hsqrt]
      calc
        _ = (36 * (ρ * scale) * (Real.sqrt ((5 : ℝ) ^ 3) * Real.sqrt (ρ ^ 3)) *
            (m * scale)⁻¹ ^ 2 * B * (Real.sqrt (scale ^ 3) * Real.sqrt scale)) * D := by ring
        _ = _ := by rw [hscaleSq]; field_simp [hm.ne', hscale.ne'] <;> ring
    _ ≤ C * ρ := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hρsqrt hρ.le) hpay
        (mul_nonneg hscale.le hD) (mul_nonneg hρ.le zero_le_one)
      have h' := mul_le_mul_of_nonneg_left h
        (show 0 ≤ 36 * Real.sqrt ((5 : ℝ) ^ 3) * m⁻¹ ^ 2 * B by positivity)
      exact h'.trans_eq (by dsimp only [C]; ring)
    _ ≤ tolerance := by
      have h := (le_div_iff₀ hd).mp hρtol
      linarith only [h, hρ]

#print axioms exists_affineLowOutput_cutoff_fraction

end NavierStokes
