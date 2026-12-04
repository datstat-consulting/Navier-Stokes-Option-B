import PeriodicCoreSourceRegistry

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- A single prefix registry extracts charged continuous source tests whose
    two Fourier input indices lie in the same prescribed finite section. -/
theorem SolvesOn.exists_supportedCoreSource_packet_registry
    {T ν horizon charge bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hhorizon : horizon < T)
    (hcharge : 0 < charge) (hbound : 0 < bound) (O : Finset WaveVector) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ horizon →
    ∀ (G : ℝ → PhysicalPeriodicSource) (M : ℝ), 0 ≤ M →
      ContinuousOn G (Icc a b) → (∀ t ∈ Icc a b, ‖G t‖ ≤ M) →
      M * Real.sqrt (b - a) ≤ bound →
      (∀ t ∈ Ioc a b, ∀ i ∉ periodicCoreSourcePairs O, physicalPeriodicSourceBasis.repr (G t) i = 0) →
      charge ≤ |∫ t in Ioc a b, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ P, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
          (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
        (charge / (2 * bound)) ^ 2 ≤
          ∑ j ∈ P, ‖∫ t in Ioc a b,
            ⟪ownershipInteractionPacketAtom (r := a) (s := b) j t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  obtain ⟨J, hJ⟩ := hu.exists_spatialChargeRegistry_on_prefix hhorizon hcharge hbound (periodicCoreSourcePairs O)
  refine ⟨J, ?_⟩
  intro a b ha hab hb G M hM hcont hpoint hnorm hsupport hwork
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let μ := ownershipTimeMeasure a b
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hpoint' : ∀ᵐ t ∂μ, ‖G t‖ ≤ M := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc a b) from measurableSet_Ioc)] with t ht
    exact hpoint t ⟨ht.1.le, ht.2⟩
  have hG : MemLp G 2 μ := MemLp.of_bound
    ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M hpoint'
  have hGnorm : ‖hG.toLp G‖ ≤ bound := (norm_toLp_annularSource_le hab hM hG hpoint').trans hnorm
  have hF := hu.memLp_physicalPeriodicSource ha (hb.trans_lt hhorizon)
  have hGI : Integrable (fun t => ⟪G t, F t⟫_ℂ) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hG.toLp G) (hF.toLp F)).congr ?_
    filter_upwards [hG.coeFn_toLp, hF.coeFn_toLp] with t hgt hft
    rw [show hG.toLp G t = G t from hgt, show hF.toLp F t = F t from hft]
  have hreal : (∫ t in Ioc a b, ⟪G t, F t⟫_ℂ).re =
      ∫ t in Ioc a b, (⟪G t, F t⟫_ℂ).re := (Complex.reCLM.integral_comp_comm hGI).symm
  have hforce : charge ≤ ‖∫ t in Ioc a b, ⟪G t, F t⟫_ℂ‖ :=
    (hwork.trans_eq (congrArg abs hreal.symm)).trans (Complex.abs_re_le_norm _)
  refine hJ ha hab hb G hG hGnorm ?_
    (fun j => (ownershipInputPacketModes j.1 ∩ O).Nonempty ∧
      (ownershipInputPacketModes j.2 ∩ O).Nonempty) ?_ hforce
  · filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc a b) from measurableSet_Ioc)] with t ht
    exact hsupport t ht
  · intro t ht j hj
    apply inner_physicalSourcePacketAtom_eq_zero_of_disjoint_support O (periodicCoreSourcePairs O)
      (fun i hi => ⟨(Finset.mem_product.mp (Finset.mem_product.mp hi).1).1,
        (Finset.mem_product.mp (Finset.mem_product.mp hi).2).1⟩)
    · exact hsupport t ht
    · exact hj

end NavierStokes
