import PeriodicProjectedSourceRegistry
import PeriodicUnrestrictedL2SourceCoverage
import PeriodicCoreSourceRegistry

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- One preassigned spatial list covers unrestricted L² tests and, when a
    test is core-supported, retains only packets meeting that core in both
    input slots. -/
theorem SolvesOn.exists_unifiedPhysicalSourceRegistry
    {T ν horizon charge bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hhorizon : horizon < T)
    (hcharge : 0 < charge) (hbound : 0 < bound) :
    ∃ J : Finset OwnershipSpatialSourceIndex,
      UnrestrictedPhysicalL2SourceCoverage hu horizon charge bound J ∧
      ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ horizon →
      ∀ (O : Finset WaveVector) (G : ℝ → PhysicalPeriodicSource)
        (hG : MemLp G 2 (ownershipTimeMeasure a b)), ‖hG.toLp G‖ ≤ bound →
        (∀ t ∈ Ioc a b, ∀ i ∉ periodicCoreSourcePairs O, physicalPeriodicSourceBasis.repr (G t) i = 0) →
        charge ≤ |∫ t in Ioc a b, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
        ∃ P : Finset OwnershipInteractionPacketIndex,
          (∀ j ∈ P, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
            (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
          (charge / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu a b P := by
  classical
  obtain ⟨D, J, hregistry⟩ := hu.exists_unrestrictedPhysicalSource_projected_registry hhorizon hcharge hbound
  refine ⟨J, ?_, ?_⟩
  · intro a b ha hab hb G hG hnorm hwork
    obtain ⟨P, hP, hmass⟩ := hregistry ha hab hb G hG hnorm hwork (fun _ => True) (by simp)
    exact ⟨P, fun j hj => (hP j hj).1, hmass⟩
  · intro a b ha hab hb O G hG hnorm hsupport hwork
    let pairs := D.filter (fun i => i ∈ periodicCoreSourcePairs O)
    let admissible (j : OwnershipSpatialSourceIndex) :=
      (ownershipInputPacketModes j.1 ∩ O).Nonempty ∧ (ownershipInputPacketModes j.2 ∩ O).Nonempty
    have hspan (t : ℝ) (ht : t ∈ Ioc a b) (j : OwnershipSpatialSourceIndex) (hj : ¬ admissible j) :
        ⟪physicalSourcePacketAtom j, physicalSourceFourierProjection D (G t)⟫_ℂ = 0 := by
      have hpairs (i : PeriodicSourceIndex) (hi : i ∈ pairs) : i.1.1 ∈ O ∧ i.2.1 ∈ O := by
        have hiO : i ∈ periodicCoreSourcePairs O := (Finset.mem_filter.mp hi).2
        exact ⟨(Finset.mem_product.mp (Finset.mem_product.mp hiO).1).1,
          (Finset.mem_product.mp (Finset.mem_product.mp hiO).2).1⟩
      have hproj : ∀ i ∉ pairs, physicalPeriodicSourceBasis.repr (physicalSourceFourierProjection D (G t)) i = 0 := by
        intro i hi
        by_cases hiD : i ∈ D
        · have hiO : i ∉ periodicCoreSourcePairs O := by
            intro h
            exact hi (Finset.mem_filter.mpr ⟨hiD, h⟩)
          exact physicalSourceFourierProjection_preserves_support D (G t) (↑(periodicCoreSourcePairs O) : Set PeriodicSourceIndex)
            (fun k hk => hsupport t ht k hk) i hiO
        · exact physicalSourceFourierProjection_repr_eq_zero_of_notMem D (G t) i hiD
      exact inner_physicalSourcePacketAtom_eq_zero_of_disjoint_support O pairs hpairs
        (physicalSourceFourierProjection D (G t)) hproj j hj
    obtain ⟨P, hP, hmass⟩ := hregistry ha hab hb G hG hnorm hwork admissible hspan
    exact ⟨P, fun j hj => ⟨(hP j hj).1, (hP j hj).2.1, (hP j hj).2.2⟩, hmass⟩

end NavierStokes
