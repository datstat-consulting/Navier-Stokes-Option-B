import PeriodicAffineSmoothInputGate
import PeriodicAffineTwoSidedInputPayment
import AntiWick

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace NavierStokes

noncomputable def physicalSourceRealMultiplier (w : PeriodicSourceIndex → ℝ) (hw : ∀ z, w z ∈ Icc (0 : ℝ) 1) :
    PhysicalPeriodicSource →L[ℂ] PhysicalPeriodicSource :=
  realL2Multiplier w (measurable_of_countable w) (fun z => (abs_of_nonneg (hw z).1).trans_le (hw z).2)

private theorem norm_physicalSourceRealMultiplier_le_cutoff
    (w : PeriodicSourceIndex → ℝ) (hw : ∀ z, w z ∈ Icc (0 : ℝ) 1)
    {S : Set PeriodicSourceIndex} (hS : MeasurableSet S) (hzero : ∀ z ∉ S, w z = 0)
    (g : PhysicalPeriodicSource) :
    ‖physicalSourceRealMultiplier w hw g‖ ≤ ‖cutoffL2 hS g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coeFn_realL2Multiplier (measurable_of_countable w)
    (fun z => (abs_of_nonneg (hw z).1).trans_le (hw z).2) g, ae_cutoffL2_eq hS g] with z hz hcut
  change ‖physicalSourceRealMultiplier w hw g z‖ ≤ _
  rw [show (physicalSourceRealMultiplier w hw g : PeriodicSourceIndex → ℂ) z = (w z : ℂ) * g z from hz, hcut]
  by_cases h : z ∈ S
  · rw [Set.indicator_of_mem h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw z).2
  · simp only [Set.indicator_of_notMem h, hzero z h, Complex.ofReal_zero, zero_mul, norm_zero, le_rfl]

noncomputable def retainedInputLargeTailWeight (w : WaveVector → ℝ) (R : ℝ) (z : PeriodicSourceIndex) : ℝ :=
  if z ∈ physicalLargeInputSet R then 1 - retainedInputPairWeight w z else 0

noncomputable def retainedInputSmallTailWeight (w : WaveVector → ℝ) (R : ℝ) (z : PeriodicSourceIndex) : ℝ :=
  if z ∈ physicalLargeInputSet R then 0 else 1 - retainedInputPairWeight w z

theorem retainedInputTailWeights_mem_Icc {w : WaveVector → ℝ} (hw : ∀ q, w q ∈ Icc (0 : ℝ) 1)
    (R : ℝ) (z : PeriodicSourceIndex) :
    retainedInputLargeTailWeight w R z ∈ Icc (0 : ℝ) 1 ∧
    retainedInputSmallTailWeight w R z ∈ Icc (0 : ℝ) 1 := by
  have h := retainedInputPairWeight_mem_Icc hw z
  have hsub : 1 - retainedInputPairWeight w z ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  by_cases hz : z ∈ physicalLargeInputSet R <;>
    simpa [retainedInputLargeTailWeight, retainedInputSmallTailWeight, hz] using hsub

/-- The smooth input gate is applied to the full canonical source.
    Its two complementary tests are dominated by the existing sharp
    small and large input tests on the same source. -/
theorem physicalSource_smoothInputGate_eq_retained_add_tails
    {w : WaveVector → ℝ} {M R : ℝ} (hM : 0 < M) (hw : ∀ q, w q ∈ Icc (0 : ℝ) 1)
    (hcore : ∀ q, q ≠ 0 → 4 * M ≤ frequencyMagnitude q → frequencyMagnitude q ≤ R → w q = 1) :
    let ret := physicalSourceRealMultiplier (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw)
    let high := physicalSourceRealMultiplier (retainedInputLargeTailWeight w R)
      (fun z => (retainedInputTailWeights_mem_Icc hw R z).1)
    let low := physicalSourceRealMultiplier (retainedInputSmallTailWeight w R)
      (fun z => (retainedInputTailWeights_mem_Icc hw R z).2)
    ∀ g : PhysicalPeriodicSource,
      g = ret g + high g + low g ∧
      ‖ret g‖ ≤ ‖g‖ ∧
      ‖high g‖ ≤ ‖cutoffL2 (measurableSet_physicalLargeInputSet R) g‖ ∧
      ‖low g‖ ≤ ‖cutoffL2 (measurableSet_physicalSmallInputSet (4 * M)) g‖ := by
  intro ret high low g
  have hRet := retainedInputPairWeight_mem_Icc hw
  have hHigh (z : PeriodicSourceIndex) := (retainedInputTailWeights_mem_Icc hw R z).1
  have hLow (z : PeriodicSourceIndex) := (retainedInputTailWeights_mem_Icc hw R z).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hAe (a : PeriodicSourceIndex → ℝ) (ha : ∀ z, a z ∈ Icc (0 : ℝ) 1) :=
      coeFn_realL2Multiplier (measurable_of_countable a)
        (fun z => (abs_of_nonneg (ha z).1).trans_le (ha z).2) g
    apply Lp.ext
    filter_upwards [hAe (retainedInputPairWeight w) hRet, hAe (retainedInputLargeTailWeight w R) hHigh,
      hAe (retainedInputSmallTailWeight w R) hLow, Lp.coeFn_add (ret g) (high g),
      Lp.coeFn_add (ret g + high g) (low g)] with z h₀ h₁ h₂ hAdd hTotal
    change (ret g + high g) z = ret g z + high g z at hAdd
    change (ret g + high g + low g) z = (ret g + high g) z + low g z at hTotal
    change ret g z = _ at h₀
    change high g z = _ at h₁
    change low g z = _ at h₂
    rw [hTotal, hAdd, h₀, h₁, h₂]
    by_cases hz : z ∈ physicalLargeInputSet R <;>
      simp [retainedInputLargeTailWeight, retainedInputSmallTailWeight, hz] <;> ring
  · exact norm_realL2Multiplier_apply_le _ _ g
  · apply norm_physicalSourceRealMultiplier_le_cutoff _ _ (measurableSet_physicalLargeInputSet R)
    intro z hz
    exact if_neg hz
  · apply norm_physicalSourceRealMultiplier_le_cutoff _ _ (measurableSet_physicalSmallInputSet (4 * M))
    intro z hz
    by_cases h : z ∈ physicalLargeInputSet R
    · exact if_pos h
    · rw [retainedInputSmallTailWeight, if_neg h, retainedInputPairWeight_eq_one_of_notMem_tails hM hcore hz h, sub_self]

#print axioms physicalSource_smoothInputGate_eq_retained_add_tails

end NavierStokes
