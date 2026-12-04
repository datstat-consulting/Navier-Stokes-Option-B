import PeriodicLocalizedInputActivity

open MeasureTheory Set

namespace NavierStokes

/-- After an integrable absolute tail debit, the signed work supplies a
    measurable nonnegative work with the same available local power bound.
    The pointwise local bound may use a moving finite packet cluster. -/
theorem exists_localized_work_after_tail_debit
    {r s charge : ℝ} (work err bound : ℝ → ℝ)
    (hInt : IntegrableOn work (Ioc r s)) (hErr : IntegrableOn err (Ioc r s))
    (hPoint : ∀ t ∈ Ioo r s, 0 ≤ bound t ∧ |work t| ≤ err t + bound t)
    (hCharge : charge + (∫ t in Ioc r s, err t) ≤ |∫ t in Ioc r s, work t|) :
    ∃ localWork : ℝ → ℝ, IntegrableOn localWork (Ioc r s) ∧
      (∀ t ∈ Ioo r s, |localWork t| ≤ bound t) ∧
      charge ≤ |∫ t in Ioc r s, localWork t| := by
  let g (t : ℝ) := |work t| - err t
  let v (t : ℝ) := (1 / 2 : ℝ) * (g t + |g t|)
  have hAbs : IntegrableOn (fun t => |work t|) (Ioc r s) := hInt.abs
  have hg : IntegrableOn g (Ioc r s) := hAbs.sub hErr
  have hv : IntegrableOn v (Ioc r s) := (hg.add hg.abs).const_mul _
  have h₀ (t : ℝ) : 0 ≤ v t := by
    dsimp only [v]
    linarith only [neg_le_abs (g t)]
  have hcredit (t : ℝ) : |work t| ≤ v t + err t := by
    dsimp only [v]
    have heq : g t = |work t| - err t := rfl
    linarith only [le_abs_self (g t), heq]
  have hPoint' (t : ℝ) (ht : t ∈ Ioo r s) : |v t| ≤ bound t := by
    obtain ⟨hB, hb⟩ := hPoint t ht
    rw [abs_of_nonneg (h₀ t)]
    by_cases h : 0 ≤ g t
    · dsimp only [v]
      rw [abs_of_nonneg h]
      have heq : g t = |work t| - err t := rfl
      linarith only [hb, heq]
    · dsimp only [v]
      rw [abs_of_neg (lt_of_not_ge h), add_neg_cancel, mul_zero]
      exact hB
  refine ⟨v, hv, hPoint', ?_⟩
  have hIntUpper : (∫ t in Ioc r s, |work t|) ≤ (∫ t in Ioc r s, v t) + (∫ t in Ioc r s, err t) := by
    rw [← integral_add hv hErr]
    exact integral_mono hAbs (hv.add hErr) hcredit
  have hWork : |∫ t in Ioc r s, work t| ≤ ∫ t in Ioc r s, |work t| := abs_integral_le_integral_abs
  linarith only [le_abs_self (∫ t in Ioc r s, v t), hCharge, hIntUpper, hWork]

end NavierStokes
