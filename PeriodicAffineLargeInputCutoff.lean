import PeriodicAffineLargeInputSource
import PhaseSpaceCompactness

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

private noncomputable abbrev physicalSourceMeasure :=
  (normalizedFrequencyMeasure 1).prod (normalizedFrequencyMeasure 1)

noncomputable def physicalLargeInputSet (R : ℝ) : Set PeriodicSourceIndex :=
  {z | R ≤ max (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1)}

theorem measurableSet_physicalLargeInputSet (R : ℝ) : MeasurableSet (physicalLargeInputSet R) :=
  (Set.to_countable _).measurableSet

private theorem ae_periodicSourceTest_one_eq
    (H : PeriodicSourceIndex → ℂ) (hH : Summable (periodicSourceKernelWeight H)) :
    (periodicSourceTest zero_lt_one H hH : PhysicalPeriodicSource) =ᵐ[physicalSourceMeasure]
      fun z => (starRingEnd ℂ) (H z) / ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ)) := by
  unfold periodicSourceTest
  refine (MemLp.coeFn_toLp _).trans (Eventually.of_forall fun z => ?_)
  change (1 : ℂ) ^ 4 * (starRingEnd ℂ) (H z) / _ = _
  simp only [one_pow, one_mul]

/-- Cutting the source test in physical frequency is exactly the
    corresponding pointwise cutoff of its kernel. -/
theorem cutoffL2_periodicSourceTest_one_indicator
    {S : Set PeriodicSourceIndex} (hS : MeasurableSet S)
    (H : PeriodicSourceIndex → ℂ) (hH : Summable (periodicSourceKernelWeight H))
    (hTail : Summable (periodicSourceKernelWeight (S.indicator H))) :
    cutoffL2 hS (periodicSourceTest zero_lt_one H hH) =
      periodicSourceTest zero_lt_one (S.indicator H) hTail := by
  apply Lp.ext
  filter_upwards [ae_cutoffL2_eq hS
    (periodicSourceTest zero_lt_one H hH), ae_periodicSourceTest_one_eq H hH,
    ae_periodicSourceTest_one_eq (S.indicator H) hTail] with z hz hfull htail
  rw [hz, htail]
  by_cases hmem : z ∈ S
  · rw [Set.indicator_of_mem hmem, hfull]
    exact congrArg (fun c : ℂ => (starRingEnd ℂ) c / _) (Set.indicator_of_mem hmem H).symm
  · rw [Set.indicator_of_notMem hmem]
    simp only [Set.indicator_of_notMem hmem, map_zero, zero_div]

/-- The large-input part is the corresponding coordinate projection of
    the full source test. -/
theorem cutoffL2_periodicSourceTest_one_largeInput (R : ℝ)
    (H : PeriodicSourceIndex → ℂ) (hH : Summable (periodicSourceKernelWeight H))
    (hTail : Summable (periodicSourceKernelWeight (largeInputSourceKernel R H))) :
    cutoffL2 (measurableSet_physicalLargeInputSet R) (periodicSourceTest zero_lt_one H hH) =
      periodicSourceTest zero_lt_one (largeInputSourceKernel R H) hTail :=
  cutoffL2_periodicSourceTest_one_indicator (measurableSet_physicalLargeInputSet R) H hH hTail

private theorem cutoffL2_add_physicalSource
    {A : Set PeriodicSourceIndex} (hA : MeasurableSet A) (u v : PhysicalPeriodicSource) :
    cutoffL2 hA (u + v) = cutoffL2 hA u + cutoffL2 hA v := by
  apply Lp.ext
  filter_upwards [ae_cutoffL2_eq hA (u + v), ae_cutoffL2_eq hA u, ae_cutoffL2_eq hA v,
    Lp.coeFn_add u v, Lp.coeFn_add (cutoffL2 hA u) (cutoffL2 hA v)] with z huv hu hv hadd hcut
  change (u + v) z = u z + v z at hadd
  change (cutoffL2 hA u + cutoffL2 hA v) z = cutoffL2 hA u z + cutoffL2 hA v z at hcut
  rw [huv, hcut, hu, hv]
  by_cases hz : z ∈ A <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem, hz,
    not_false_eq_true, add_zero, hadd]

theorem cutoffL2_periodicSourceTest_one_finset_indicator {ι : Type*} (I : Finset ι)
    {S : Set PeriodicSourceIndex} (hS : MeasurableSet S)
    (H : ι → PeriodicSourceIndex → ℂ) (hH : ∀ j, Summable (periodicSourceKernelWeight (H j)))
    (hTail : ∀ j, Summable (periodicSourceKernelWeight (S.indicator (H j)))) :
    cutoffL2 hS (∑ j ∈ I, periodicSourceTest zero_lt_one (H j) (hH j)) =
      ∑ j ∈ I, periodicSourceTest zero_lt_one (S.indicator (H j)) (hTail j) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply norm_eq_zero.mp
    have h := norm_cutoffL2_le hS (0 : PhysicalPeriodicSource)
    rw [norm_zero] at h
    exact le_antisymm h (norm_nonneg _)
  | insert j I hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, cutoffL2_add_physicalSource, ih,
      cutoffL2_periodicSourceTest_one_indicator hS (H j) (hH j) (hTail j)]

theorem cutoffL2_periodicSourceTest_one_finset_largeInput {ι : Type*} (I : Finset ι) (R : ℝ)
    (H : ι → PeriodicSourceIndex → ℂ) (hH : ∀ j, Summable (periodicSourceKernelWeight (H j)))
    (hTail : ∀ j, Summable (periodicSourceKernelWeight (largeInputSourceKernel R (H j)))) :
    cutoffL2 (measurableSet_physicalLargeInputSet R) (∑ j ∈ I, periodicSourceTest zero_lt_one (H j) (hH j)) =
      ∑ j ∈ I, periodicSourceTest zero_lt_one (largeInputSourceKernel R (H j)) (hTail j) :=
  cutoffL2_periodicSourceTest_one_finset_indicator I (measurableSet_physicalLargeInputSet R) H hH hTail

theorem norm_cutoffL2_sub_other_cutoff_le
    {A B : Set PeriodicSourceIndex} (hA : MeasurableSet A) (hB : MeasurableSet B) (f : PhysicalPeriodicSource) :
    ‖cutoffL2 hA (f - cutoffL2 hB f)‖ ≤ ‖cutoffL2 hA f‖ := by
  have hcut : cutoffL2 hA (f - cutoffL2 hB f) = cutoffL2 hB.compl (cutoffL2 hA f) := by
    apply Lp.ext
    filter_upwards [ae_cutoffL2_eq hA (f - cutoffL2 hB f), ae_cutoffL2_eq hB.compl (cutoffL2 hA f),
      ae_cutoffL2_eq hA f, ae_cutoffL2_eq hB f, Lp.coeFn_sub f (cutoffL2 hB f)] with z hleft hright ha hb hsub
    change (f - cutoffL2 hB f) z = f z - cutoffL2 hB f z at hsub
    rw [hleft, hright]
    by_cases hzA : z ∈ A
    · rw [Set.indicator_of_mem hzA, hsub, hb]
      by_cases hzB : z ∈ B
      · rw [Set.indicator_of_mem hzB, Set.indicator_of_notMem (fun h : z ∈ Bᶜ => h hzB), sub_self]
      · rw [Set.indicator_of_notMem hzB, Set.indicator_of_mem (show z ∈ Bᶜ from hzB),
          ha, Set.indicator_of_mem hzA, sub_zero]
    · rw [Set.indicator_of_notMem hzA]
      by_cases hzB : z ∈ B
      · rw [Set.indicator_of_notMem (fun h : z ∈ Bᶜ => h hzB)]
      · rw [Set.indicator_of_mem (show z ∈ Bᶜ from hzB), ha, Set.indicator_of_notMem hzA]
  rw [hcut]
  exact norm_cutoffL2_le hB.compl (cutoffL2 hA f)

theorem norm_sub_cutoffL2_physicalSource_le
    {A : Set PeriodicSourceIndex} (hA : MeasurableSet A) (f : PhysicalPeriodicSource) :
    ‖f - cutoffL2 hA f‖ ≤ ‖f‖ := by
  have hcut : f - cutoffL2 hA f = cutoffL2 hA.compl f := by
    apply Lp.ext
    filter_upwards [ae_cutoffL2_eq hA f, ae_cutoffL2_eq hA.compl f, Lp.coeFn_sub f (cutoffL2 hA f)]
      with z hc hcc hsub
    change (f - cutoffL2 hA f) z = f z - cutoffL2 hA f z at hsub
    rw [hsub, hc, hcc]
    by_cases hz : z ∈ A <;> simp [hz]
  rw [hcut]
  exact norm_cutoffL2_le hA.compl f

#print axioms cutoffL2_periodicSourceTest_one_finset_largeInput
#print axioms norm_cutoffL2_sub_other_cutoff_le
#print axioms norm_sub_cutoffL2_physicalSource_le

end NavierStokes
