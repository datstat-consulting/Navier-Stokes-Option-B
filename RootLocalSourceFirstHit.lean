import ContinuousResidualFirstHit
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 1400000 in
/-- Record the first crossing of a signed source test on its actual
    ownership prefix. Normalizing on that prefix preserves chronology
    and gives the exact prescribed ownership norm. -/
theorem exists_first_ownershipNormalized_source_crossing_of_intervalIntegrable
    {a b δ C : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hC : 0 < C)
    (source test : ℝ → H)
    (hPair : IntervalIntegrable (fun t => ⟪source t, test t⟫_ℝ) volume a b)
    (hMem : MemLp test 2 ((volume : Measure ℝ).restrict (Ioc a b)))
    (hCap : (eLpNorm test 2 ((volume : Measure ℝ).restrict (Ioc a b))).toReal ≤ C)
    (hCharge : δ < |∫ t in a..b, ⟪source t, test t⟫_ℝ|) :
    ∃ q ∈ Ioo a b, ∃ c : ℝ, 1 ≤ c ∧
      let G (t : ℝ) := c • test t
      let μ := (volume : Measure ℝ).restrict (Ioc a q)
      (∃ hG : MemLp G 2 μ, ‖hG.toLp G‖ = C) ∧
      |∫ t in a..q, ⟪source t, G t⟫_ℝ| = c * δ ∧
      (∀ t ∈ Ico a q, |∫ s in a..t, ⟪source s, G s⟫_ℝ| < c * δ) := by
  let run (q : ℝ) := ∫ t in a..q, ⟪source t, test t⟫_ℝ
  have hRun : ContinuousOn run (Icc a b) := by
    simpa only [run, uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hPair (left_mem_uIcc : a ∈ uIcc a b)
  have hStart : |run a| < δ := by
    simpa only [run, intervalIntegral.integral_same, abs_zero] using hδ
  obtain ⟨q, hq, hHit, hBefore⟩ := exists_first_crossing hab hRun.abs hStart hCharge.le
  have hq' : q ∈ Ioo a b := by
    refine ⟨hq.1, lt_of_le_of_ne hq.2 ?_⟩
    intro heq
    exact hCharge.ne (heq ▸ hHit).symm
  let μ := (volume : Measure ℝ).restrict (Ioc a q)
  have hMeasure : μ ≤ (volume : Measure ℝ).restrict (Ioc a b) :=
    Measure.restrict_mono (Ioc_subset_Ioc_right hq'.2.le) le_rfl
  have hOn : MemLp test 2 μ := hMem.mono_measure hMeasure
  let k := (eLpNorm test 2 μ).toReal
  have hPos : 0 < k := by
    by_contra! hNonpos
    have hz : ‖hOn.toLp test‖ = 0 := by
      rw [Lp.norm_toLp]
      exact le_antisymm hNonpos ENNReal.toReal_nonneg
    have hZero : hOn.toLp test = 0 := norm_eq_zero.mp hz
    have hAE : test =ᵐ[μ] (0 : ℝ → H) := by
      have hCoeff := hOn.coeFn_toLp
      rw [hZero] at hCoeff
      exact hCoeff.symm.trans (Lp.coeFn_zero H 2 μ)
    have hPairZero : (∫ t in a..q, ⟪source t, test t⟫_ℝ) = 0 := by
      rw [intervalIntegral.integral_of_le hq'.1.le]
      change (∫ t, ⟪source t, test t⟫_ℝ ∂μ) = 0
      rw [integral_congr_ae (hAE.mono fun t ht =>
        show ⟪source t, test t⟫_ℝ = (0 : ℝ) by rw [ht, Pi.zero_apply, inner_zero_right]), integral_const]
      simp
    change |∫ t in a..q, ⟪source t, test t⟫_ℝ| = δ at hHit
    rw [hPairZero, abs_zero] at hHit
    exact (ne_of_lt hδ) hHit
  have hSmall : k ≤ C := by
    exact (ENNReal.toReal_mono hMem.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure (f := test) (p := 2) hMeasure)).trans hCap
  let c := C / k
  have hc : 1 ≤ c := (one_le_div hPos).2 hSmall
  have hc₀ : 0 < c := div_pos hC hPos
  let G (t : ℝ) := c • test t
  have hG : MemLp G 2 μ := hOn.const_smul c
  have hNorm : ‖hG.toLp G‖ = C := by
    change ‖hG.toLp (c • test)‖ = C
    rw [Lp.norm_toLp, eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
      Real.norm_of_nonneg hc₀.le, ENNReal.toReal_ofReal hc₀.le]
    change C / k * k = C
    exact div_mul_cancel₀ _ hPos.ne'
  have hScale (t : ℝ) : |∫ s in a..t, ⟪source s, G s⟫_ℝ| =
      c * |∫ s in a..t, ⟪source s, test s⟫_ℝ| := by
    simp only [G, real_inner_smul_right, intervalIntegral.integral_const_mul, abs_mul, abs_of_pos hc₀]
  refine ⟨q, hq', c, hc, ⟨hG, hNorm⟩, (hScale q).trans ?_, fun t ht => ?_⟩
  · exact congrArg (c * ·) hHit
  · rw [hScale]
    exact mul_lt_mul_of_pos_left (hBefore t ht) hc₀

/-- Continuous source data and test data give the required integrable signed pairing. -/
theorem exists_first_ownershipNormalized_source_crossing
    {a b δ C : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hC : 0 < C)
    (source test : ℝ → H) (hSource : ContinuousOn source (Icc a b))
    (hTest : ContinuousOn test (Icc a b))
    (hMem : MemLp test 2 ((volume : Measure ℝ).restrict (Ioc a b)))
    (hCap : (eLpNorm test 2 ((volume : Measure ℝ).restrict (Ioc a b))).toReal ≤ C)
    (hCharge : δ < |∫ t in a..b, ⟪source t, test t⟫_ℝ|) :
    ∃ q ∈ Ioo a b, ∃ c : ℝ, 1 ≤ c ∧
      let G (t : ℝ) := c • test t
      let μ := (volume : Measure ℝ).restrict (Ioc a q)
      (∃ hG : MemLp G 2 μ, ‖hG.toLp G‖ = C) ∧
      |∫ t in a..q, ⟪source t, G t⟫_ℝ| = c * δ ∧
      (∀ t ∈ Ico a q, |∫ s in a..t, ⟪source s, G s⟫_ℝ| < c * δ) :=
  exists_first_ownershipNormalized_source_crossing_of_intervalIntegrable hab hδ hC source test
    ((hSource.inner hTest).intervalIntegrable_of_Icc hab) hMem hCap hCharge

end NavierStokes
