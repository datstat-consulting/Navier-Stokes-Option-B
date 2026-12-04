import RootResidualRegistryDual
import RootCoreResidualSigns

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- A failed signed core test detects one of the thirteen actual sector
    rows with the same test and at least a thirteenth of the tolerance. -/
theorem exists_rootCoreSector_of_signedResidual_test_gt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure ℝ} (φ : Lp H 4 μ) (sector : Fin 13 → Lp H (4 / 3) μ)
    {r : Lp H (4 / 3) μ} (hrow : r = rootSignedCoreResidual sector) {δ : ℝ}
    (hBad : δ < |∫ t, ⟪r t, φ t⟫_ℝ ∂μ|) :
    ∃ i : Fin 13, δ / 13 < |∫ t, ⟪sector i t, φ t⟫_ℝ ∂μ| := by
  let L := rootResidualTimePairingLeft φ
  have h : δ < |rootSignedCoreResidual (L ∘ sector)| := by
    change δ < |L r| at hBad
    rwa [hrow, rootSignedCoreResidual_map] at hBad
  by_contra! hEach
  have hNorm : |rootSignedCoreResidual (L ∘ sector)| ≤ δ := by
    rw [rootSignedCoreResidual, ← Real.norm_eq_abs]
    calc
      _ ≤ ∑ i : Fin 13, ‖rootCoreSignedTerm i ((L ∘ sector) i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 13, δ / 13 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i.val = 0 ∨ 5 ≤ i.val ∧ i.val ≤ 8
        · simpa only [rootCoreSignedTerm, if_pos hi, Function.comp_apply,
            rootResidualTimePairingLeft_apply, Real.norm_eq_abs] using hEach i
        · simpa only [rootCoreSignedTerm, if_neg hi, norm_neg, Function.comp_apply,
            rootResidualTimePairingLeft_apply, Real.norm_eq_abs] using hEach i
      _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  exact h.not_ge hNorm

#print axioms exists_rootCoreSector_of_signedResidual_test_gt

end NavierStokes
