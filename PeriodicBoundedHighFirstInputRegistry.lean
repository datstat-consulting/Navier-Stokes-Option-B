import PeriodicHighFirstInputSourceRegistry

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 7500000 in
/-- A cutoff-supported physical source can be classified in one preassigned
    registry with both input contacts and the high first input retained on
    the same charged bundle. -/
theorem SolvesOn.exists_boundedHighFirstInputPhysicalSourceCoverage
    {T ν horizon charge bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hhorizon : horizon < T)
    (hcharge : 0 < charge) (hbound : 0 < bound) :
    ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ {a b floor lower : ℝ}, 0 ≤ a → a < b → b ≤ horizon → 0 < floor → 4 * floor ≤ lower →
      ∀ (O : Finset WaveVector) (G : ℝ → PhysicalPeriodicSource)
        (hG : MemLp G 2 (ownershipTimeMeasure a b)), ‖hG.toLp G‖ ≤ bound →
      (∀ t ∈ Ioc a b, ∀ i : PeriodicSourceIndex, frequencyMagnitude i.1.1 < lower →
        physicalPeriodicSourceBasis.repr (G t) i = 0) →
      (∀ t ∈ Ioc a b, ∀ i ∉ periodicCoreSourcePairs O, physicalPeriodicSourceBasis.repr (G t) i = 0) →
      charge ≤ |∫ t in Ioc a b, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ P, j.2 ∈ J ∧ ownershipInputPacketAboveFloor floor j.2.1 ∧
          (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧ (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
        (charge / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu a b P := by
  classical
  obtain ⟨D, J, hregistry⟩ := hu.exists_unrestrictedPhysicalSource_projected_registry hhorizon hcharge hbound
  refine ⟨J, ?_⟩
  intro a b floor lower ha hab hb hfloor hgap O G hG hnorm hhigh hfinite hwork
  let pairs := D.filter (fun i => i ∈ periodicCoreSourcePairs O)
  let incident (j : OwnershipSpatialSourceIndex) :=
    (ownershipInputPacketModes j.1 ∩ O).Nonempty ∧ (ownershipInputPacketModes j.2 ∩ O).Nonempty
  let admissible (j : OwnershipSpatialSourceIndex) := ownershipInputPacketAboveFloor floor j.1 ∧ incident j
  have hpairs (i : PeriodicSourceIndex) (hi : i ∈ pairs) : i.1.1 ∈ O ∧ i.2.1 ∈ O := by
    have hiO : i ∈ periodicCoreSourcePairs O := (Finset.mem_filter.mp hi).2
    exact ⟨(Finset.mem_product.mp (Finset.mem_product.mp hiO).1).1,
      (Finset.mem_product.mp (Finset.mem_product.mp hiO).2).1⟩
  have hGpairs (t : ℝ) (ht : t ∈ Ioc a b) (i : PeriodicSourceIndex) (hi : i ∉ pairs) :
      physicalPeriodicSourceBasis.repr (physicalSourceFourierProjection D (G t)) i = 0 := by
    by_cases hD : i ∈ D
    · have hO : i ∉ periodicCoreSourcePairs O := fun hiO => hi (Finset.mem_filter.mpr ⟨hD, hiO⟩)
      exact physicalSourceFourierProjection_preserves_support D (G t) (↑(periodicCoreSourcePairs O) : Set PeriodicSourceIndex)
        (fun k hk => hfinite t ht k hk) i hO
    · exact physicalSourceFourierProjection_repr_eq_zero_of_notMem D (G t) i hD
  have hspan (t : ℝ) (ht : t ∈ Ioc a b) (j : OwnershipSpatialSourceIndex) (hj : ¬ admissible j) :
      ⟪physicalSourcePacketAtom j, physicalSourceFourierProjection D (G t)⟫_ℂ = 0 := by
    by_cases hhighJ : ownershipInputPacketAboveFloor floor j.1
    · exact inner_physicalSourcePacketAtom_eq_zero_of_disjoint_support O pairs hpairs
        (physicalSourceFourierProjection D (G t)) (hGpairs t ht) j (fun hi => hj ⟨hhighJ, hi⟩)
    · exact inner_projectedPhysicalSource_eq_zero_of_firstInput_gap hfloor hgap D (G t) (hhigh t ht) j hhighJ
  exact hregistry ha hab hb G hG hnorm hwork admissible hspan

/-- Either selected side of any retained subbundle has all its modes
    bounded by four times the source cutoff. -/
theorem ownershipInputClusterModes_le_of_bounded_bundle
    {R : ℝ} {O : Finset WaveVector} (hO : O ⊆ annularCutoffModes R)
    {P Q : Finset OwnershipInteractionPacketIndex} (hQ : Q ⊆ P)
    (hcontacts : ∀ j ∈ P, (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
      (ownershipInputPacketModes j.2.2 ∩ O).Nonempty)
    (second : Bool) (n : WaveVector)
    (hn : n ∈ ownershipInputClusterModes (Q.image fun j => if second then j.2.2 else j.2.1)) :
    frequencyMagnitude n ≤ 4 * R := by
  obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
  have hc : (ownershipInputPacketModes (if second then p.2.2 else p.2.1) ∩ O).Nonempty := by
    cases second
    · simpa using (hcontacts p (hQ hp)).1
    · simpa using (hcontacts p (hQ hp)).2
  obtain ⟨m, hm⟩ := hc
  exact ownershipInputPacket_frequency_le_of_cutoff_overlap
    ⟨m, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm).1, hO (Finset.mem_inter.mp hm).2⟩⟩ hnj

#print axioms SolvesOn.exists_boundedHighFirstInputPhysicalSourceCoverage
#print axioms ownershipInputClusterModes_le_of_bounded_bundle

end NavierStokes
