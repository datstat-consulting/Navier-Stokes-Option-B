import PeriodicAffineLargeInputSupport
import PeriodicAffineCutoffAdjointSmallInput
import PeriodicBoundedHighFirstInputRegistry
import PeriodicCoreRegisteredParent

open MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- The retained two-sided source uses the same finite annulus on both
    input coordinates. -/
theorem physicalPeriodicSourceBasis_repr_sub_twoSidedInput_outside_core
    {M R : ℝ} (hM : 0 ≤ M) (G : PhysicalPeriodicSource) (z : PeriodicSourceIndex) :
    let O := (annularCutoffModes R).filter (fun n => M < frequencyMagnitude n)
    let F := G - cutoffL2 (measurableSet_physicalLargeInputSet R) G
    z ∉ periodicCoreSourcePairs O →
    physicalPeriodicSourceBasis.repr (F - cutoffL2 (measurableSet_physicalSmallInputSet M) F) z = 0 := by
  classical
  intro O F hz
  rw [physicalPeriodicSourceBasis_repr_sub_cutoff]
  by_cases hsmall : z ∈ physicalSmallInputSet M
  · rw [if_pos hsmall]
  · rw [if_neg hsmall, physicalPeriodicSourceBasis_repr_sub_largeInput]
    by_cases hlarge : z ∈ physicalLargeInputSet R
    · rw [if_pos hlarge]
    · have hlo : M < min (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1) := lt_of_not_ge hsmall
      have hhi : max (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1) < R := lt_of_not_ge hlarge
      have hfirst : z.1.1 ∈ O := by
        have hm : M < frequencyMagnitude z.1.1 := hlo.trans_le (min_le_left _ _)
        have hz₀ : z.1.1 ≠ 0 := by
          intro hn
          rw [hn, frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hm
          exact hM.not_gt hm
        exact Finset.mem_filter.mpr ⟨mem_annularCutoffModes.mpr
          ⟨hz₀, (le_max_left _ _).trans hhi.le⟩, hm⟩
      have hsecond : z.2.1 ∈ O := by
        have hm : M < frequencyMagnitude z.2.1 := hlo.trans_le (min_le_right _ _)
        have hz₀ : z.2.1 ≠ 0 := by
          intro hn
          rw [hn, frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hm
          exact hM.not_gt hm
        exact Finset.mem_filter.mpr ⟨mem_annularCutoffModes.mpr
          ⟨hz₀, (le_max_right _ _).trans hhi.le⟩, hm⟩
      exact (hz (Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hfirst, Finset.mem_univ _⟩, Finset.mem_product.mpr ⟨hsecond, Finset.mem_univ _⟩⟩)).elim

/-- Both input-side choices inherit the same annular bounds from the
    contact conditions on the charged bundle. -/
theorem ownershipInputClusterModes_annular_of_bounded_bundle
    {M R : ℝ} (hM : 0 < M) {O : Finset WaveVector}
    (hlo : ∀ m ∈ O, M ≤ frequencyMagnitude m) (hhi : O ⊆ annularCutoffModes R)
    {P Q : Finset OwnershipInteractionPacketIndex} (hQ : Q ⊆ P)
    (hcontacts : ∀ j ∈ P, (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
      (ownershipInputPacketModes j.2.2 ∩ O).Nonempty)
    (second : Bool) (n : WaveVector)
    (hn : n ∈ ownershipInputClusterModes (Q.image fun j => if second then j.2.2 else j.2.1)) :
    M / 16 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * R := by
  refine ⟨?_, ownershipInputClusterModes_le_of_bounded_bundle hhi hQ hcontacts second n hn⟩
  obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
  have hc : (ownershipInputPacketModes (if second then p.2.2 else p.2.1) ∩ O).Nonempty := by
    cases second
    · simpa using (hcontacts p (hQ hp)).1
    · simpa using (hcontacts p (hQ hp)).2
  exact ownershipInputPacketAboveFloor_of_core_contact hM O hlo _ hc n hnj

#print axioms physicalPeriodicSourceBasis_repr_sub_twoSidedInput_outside_core
#print axioms ownershipInputClusterModes_annular_of_bounded_bundle

end NavierStokes
