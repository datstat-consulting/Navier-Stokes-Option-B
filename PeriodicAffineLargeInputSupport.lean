import PeriodicAffineLargeInputCutoff
import PeriodicSourceOwnership
import AnnularRecurrentRegistry
import PeriodicCoreSourceRegistry

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace NavierStokes

private noncomputable abbrev sourceMeasure : Measure PeriodicSourceIndex :=
  (normalizedFrequencyMeasure 1).prod (normalizedFrequencyMeasure 1)

private theorem sourceMeasure_singleton (z : PeriodicSourceIndex) : sourceMeasure {z} = 1 := by
  rw [show ({z} : Set PeriodicSourceIndex) = {z.1} ×ˢ {z.2} by ext; simp [Prod.ext_iff],
    Measure.prod_prod]
  simp [normalizedFrequencyMeasure]

private theorem eq_everywhere_of_ae_physicalSource {f g : PeriodicSourceIndex → ℂ}
    (h : f =ᵐ[sourceMeasure] g) (z : PeriodicSourceIndex) : f z = g z := by
  by_contra hz
  have hzero : sourceMeasure {x | ¬ f x = g x} = 0 := ae_iff.mp h
  have hsub : ({z} : Set PeriodicSourceIndex) ⊆ {x | ¬ f x = g x} := by
    intro x hx
    rwa [mem_singleton_iff.mp hx]
  have hle := measure_mono (μ := sourceMeasure) hsub
  rw [sourceMeasure_singleton, hzero] at hle
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ≥0∞) < 1)) hle

/-- The remainder of a coordinate cutoff keeps each coefficient in the
    complementary frequency set and vanishes on the cutoff. -/
theorem physicalPeriodicSourceBasis_repr_sub_cutoff
    {A : Set PeriodicSourceIndex} (hA : MeasurableSet A) (G : PhysicalPeriodicSource) (z : PeriodicSourceIndex) :
    let tail := cutoffL2 hA G
    physicalPeriodicSourceBasis.repr (G - tail) z =
      if z ∈ A then 0 else physicalPeriodicSourceBasis.repr G z := by
  classical
  intro tail
  have htail : tail z = A.indicator G z :=
    eq_everywhere_of_ae_physicalSource (ae_cutoffL2_eq hA G) z
  rw [map_sub]
  change physicalPeriodicSourceBasis.repr G z - physicalPeriodicSourceBasis.repr tail z = _
  rw [physicalPeriodicSourceBasis_repr tail, htail]
  by_cases hmem : z ∈ A
  · rw [if_pos hmem, Set.indicator_of_mem hmem, physicalPeriodicSourceBasis_repr, sub_self]
  · rw [if_neg hmem, Set.indicator_of_notMem hmem, sub_zero]

theorem physicalPeriodicSourceBasis_repr_sub_largeInput
    (R : ℝ) (G : PhysicalPeriodicSource) (z : PeriodicSourceIndex) :
    let tail := cutoffL2 (measurableSet_physicalLargeInputSet R) G
    physicalPeriodicSourceBasis.repr (G - tail) z =
      if z ∈ physicalLargeInputSet R then 0 else physicalPeriodicSourceBasis.repr G z :=
  physicalPeriodicSourceBasis_repr_sub_cutoff (measurableSet_physicalLargeInputSet R) G z

theorem physicalPeriodicSourceBasis_repr_sub_largeInput_outside_core
    (R : ℝ) (G : PhysicalPeriodicSource)
    (hzero : ∀ z : PeriodicSourceIndex, z.1.1 = 0 ∨ z.2.1 = 0 → physicalPeriodicSourceBasis.repr G z = 0)
    (z : PeriodicSourceIndex) (hz : z ∉ periodicCoreSourcePairs (annularCutoffModes R)) :
    physicalPeriodicSourceBasis.repr (G - cutoffL2 (measurableSet_physicalLargeInputSet R) G) z = 0 := by
  rw [physicalPeriodicSourceBasis_repr_sub_largeInput]
  by_cases hlarge : z ∈ physicalLargeInputSet R
  · rw [if_pos hlarge]
  · rw [if_neg hlarge]
    apply hzero
    by_contra hnonzero
    push_neg at hnonzero
    have hbelow : max (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1) < R :=
      lt_of_not_ge hlarge
    have hfirst : z.1.1 ∈ annularCutoffModes R :=
      mem_annularCutoffModes.mpr ⟨hnonzero.1, (le_max_left _ _).trans hbelow.le⟩
    have hsecond : z.2.1 ∈ annularCutoffModes R :=
      mem_annularCutoffModes.mpr ⟨hnonzero.2, (le_max_right _ _).trans hbelow.le⟩
    exact hz (Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hfirst, Finset.mem_univ _⟩, Finset.mem_product.mpr ⟨hsecond, Finset.mem_univ _⟩⟩)

#print axioms physicalPeriodicSourceBasis_repr_sub_largeInput
#print axioms physicalPeriodicSourceBasis_repr_sub_largeInput_outside_core

end NavierStokes
