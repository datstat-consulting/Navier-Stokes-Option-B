import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace NavierStokes

/-- The two collar radii and the errors of the signed reconstruction can be
    chosen before the root scale and its interval. -/
theorem exists_periodicAffineCollar_error_allocation {m : ℕ} (hm : 0 < m)
    {B C c D amp ν δ duration budget : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : 0 < c) (hD : 0 ≤ D)
    (hAmp : 0 ≤ amp) (hν : 0 < ν) (hδ : 0 < δ) (hDuration : 0 < duration) (hBudget : 0 ≤ budget) :
    ∃ ε > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ Lphase ≥ (0 : ℝ), ∃ Lanchor > (0 : ℝ),
      ((1 + Lphase) ^ m)⁻¹ ≤ ε ∧ Real.sqrt (B * D ^ 3) / (c * Lanchor) ^ m ≤ ε ∧
      ∀ {scale dissipation width : ℝ}, 0 < scale → 0 ≤ dissipation → scale * dissipation ≤ budget →
        width ≤ duration →
        δ / 4 + (ε₀ * width + ((ε * (C * amp) * scale) / ν) * dissipation) ≤ δ / 2 := by
  let K := C * amp / ν
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hC hAmp) hν.le
  let ε := δ / (8 * (1 + K * budget))
  let ε₀ := δ / (8 * (1 + duration))
  have hDen : 0 < 1 + K * budget := by positivity
  have hDen₀ : 0 < 1 + duration := by positivity
  have hε : 0 < ε := div_pos hδ (mul_pos (by norm_num) hDen)
  have hε₀ : 0 < ε₀ := div_pos hδ (mul_pos (by norm_num) hDen₀)
  let Lphase : ℝ := ε⁻¹
  let R := Real.sqrt (B * D ^ 3)
  have hR : 0 ≤ R := by
    dsimp only [R]
    rw [Real.sqrt_mul hB, show Real.sqrt (D ^ 3) = Real.sqrt (D ^ 2 * D) by ring_nf]
    rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD]
    positivity
  let Lanchor := (1 + R / ε) / c
  have hLphase : 0 ≤ Lphase := (inv_pos.mpr hε).le
  have hLanchor : 0 < Lanchor := div_pos (by positivity) hc
  have hPhaseBase : 1 ≤ 1 + Lphase := by linarith only [hLphase]
  have hAnchorEq : c * Lanchor = 1 + R / ε := by
    dsimp only [Lanchor]
    field_simp [hc.ne']
  have hAnchorBase : 1 ≤ c * Lanchor := by
    rw [hAnchorEq]
    linarith only [div_nonneg hR hε.le]
  have hPhasePower : 1 + Lphase ≤ (1 + Lphase) ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ hPhaseBase (Nat.succ_le_iff.mpr hm)
  have hAnchorPower : c * Lanchor ≤ (c * Lanchor) ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ hAnchorBase (Nat.succ_le_iff.mpr hm)
  refine ⟨ε, hε, ε₀, hε₀, Lphase, hLphase, Lanchor, hLanchor, ?_, ?_, ?_⟩
  · rw [← one_div]
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hPhaseBase) m)).mpr
    calc
      1 = ε * Lphase := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * (1 + Lphase) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hPhasePower hε.le
  · change R / (c * Lanchor) ^ m ≤ ε
    apply (div_le_iff₀ (pow_pos (mul_pos hc hLanchor) m)).mpr
    have hRdiv : R / ε ≤ c * Lanchor := by rw [hAnchorEq]; linarith
    have hMul := mul_le_mul_of_nonneg_right (hRdiv.trans hAnchorPower) hε.le
    simpa only [div_mul_cancel₀ R hε.ne', mul_comm] using hMul
  · intro scale dissipation width hScale hDiss hPay hWidth
    have hTime : ε₀ * width ≤ δ / 8 := by
      calc
        _ ≤ ε₀ * (1 + duration) := mul_le_mul_of_nonneg_left (by linarith only [hWidth]) hε₀.le
        _ = _ := by dsimp only [ε₀]; field_simp [hDen₀.ne']
    have hTail : ((ε * (C * amp) * scale) / ν) * dissipation ≤ δ / 8 := by
      calc
        _ = ε * (K * (scale * dissipation)) := by dsimp only [K]; ring
        _ ≤ ε * (K * budget) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPay hK) hε.le
        _ ≤ ε * (1 + K * budget) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ = _ := by dsimp only [ε]; field_simp [hDen.ne']
    linarith only [hTime, hTail]

end NavierStokes
