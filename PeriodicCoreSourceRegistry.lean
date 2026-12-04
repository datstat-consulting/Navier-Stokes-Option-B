import PeriodicCorePhysicalSourceWindow
import AnnularRecurrentOwnership

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- Fourier indices on which the two-input core source test can live. -/
def periodicCoreSourcePairs (O : Finset WaveVector) : Finset PeriodicSourceIndex :=
  (O.product (Finset.univ : Finset (Fin 3))).product
    (O.product (Finset.univ : Finset (Fin 3)))

theorem periodicCorePhysicalSourceTest_repr_eq_zero_of_notMem
    (O : Finset WaveVector) (scale origin : ℝ)
    (p₀ p₂ : ℝ → WaveVector → ℝ) (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) (i : PeriodicSourceIndex)
    (hi : i ∉ periodicCoreSourcePairs O) :
    physicalPeriodicSourceBasis.repr (periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t) i = 0 := by
  obtain ⟨H, hH⟩ := periodicCoreConvectionSourceTest_exists_finite 1 O
    (periodicCoreComplexFilter O (p₀ (normalizedTime scale origin t)) (p₂ (normalizedTime scale origin t))
      (Q (normalizedTime scale origin t)) (C (normalizedTime scale origin t)))
    (periodicCoreSourceProfile O scale (z (normalizedTime scale origin t)))
  have hzero : physicalPeriodicSourceBasis.repr
      (finitePeriodicSourceTest 1 (periodicCoreSourcePairs O) H) i = 0 :=
    finitePeriodicSourceTest_one_repr_eq_zero_of_notMem _ H i hi
  change physicalPeriodicSourceBasis.repr
    (finitePeriodicSourceTest 1 ((O.product (Finset.univ : Finset (Fin 3))).product
      (O.product (Finset.univ : Finset (Fin 3)))) H) i = 0 at hzero
  dsimp only [periodicCorePhysicalSourceTest]
  rw [hH, map_smul, lp.coeFn_smul, Pi.smul_apply, hzero, smul_zero]

theorem inner_periodicCorePhysicalSourceTest_eq_zero_of_disjoint
    (O : Finset WaveVector) (scale origin : ℝ)
    (p₀ p₂ : ℝ → WaveVector → ℝ) (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (z : ℝ → PeriodicCoreEnergySpace O) (t : ℝ) (j : OwnershipSpatialSourceIndex)
    (hj : ¬((ownershipInputPacketModes j.1 ∩ O).Nonempty ∧
      (ownershipInputPacketModes j.2 ∩ O).Nonempty)) :
    ⟪physicalSourcePacketAtom j, periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t⟫_ℂ = 0 := by
  apply inner_physicalSourcePacketAtom_eq_zero_of_disjoint_support O (periodicCoreSourcePairs O)
    (fun i hi => ⟨(Finset.mem_product.mp (Finset.mem_product.mp hi).1).1,
      (Finset.mem_product.mp (Finset.mem_product.mp hi).2).1⟩)
  · exact fun i hi => periodicCorePhysicalSourceTest_repr_eq_zero_of_notMem O scale origin p₀ p₂ Q C z t i hi
  · exact hj

/-- A fixed prefix registry extracts the charge of any continuous physical
    core test with the prescribed bound. Both packet inputs meet the core
    band; no output-frequency support is assumed. -/
theorem SolvesOn.exists_periodicCoreSource_packet_registry
    {T ν horizon charge bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hhorizon : horizon < T)
    (hcharge : 0 < charge) (hbound : 0 < bound) (O : Finset WaveVector) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ horizon →
    ∀ (scale origin : ℝ) (p₀ p₂ : ℝ → WaveVector → ℝ)
      (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (z : ℝ → PeriodicCoreEnergySpace O)
      (M : ℝ), 0 ≤ M →
      ContinuousOn (periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z) (Icc a b) →
      (∀ t ∈ Icc a b, ‖periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t‖ ≤ M) →
      M * Real.sqrt (b - a) ≤ bound →
      charge ≤ |∫ t in Ioc a b,
        (⟪periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ P, j.2 ∈ J ∧ (ownershipInputPacketModes j.2.1 ∩ O).Nonempty ∧
          (ownershipInputPacketModes j.2.2 ∩ O).Nonempty) ∧
        (charge / (2 * bound)) ^ 2 ≤
          ∑ j ∈ P, ‖∫ t in Ioc a b,
            ⟪ownershipInteractionPacketAtom (r := a) (s := b) j t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  obtain ⟨J, hJ⟩ := hu.exists_spatialChargeRegistry_on_prefix hhorizon hcharge hbound (periodicCoreSourcePairs O)
  refine ⟨J, ?_⟩
  intro a b ha hab hb scale origin p₀ p₂ Q C z M hM hcont hpoint hnorm hwork
  let G := periodicCorePhysicalSourceTest O scale origin p₀ p₂ Q C z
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
  · exact Filter.Eventually.of_forall (fun t i hi =>
      periodicCorePhysicalSourceTest_repr_eq_zero_of_notMem O scale origin p₀ p₂ Q C z t i hi)
  · intro t ht j hj
    exact inner_periodicCorePhysicalSourceTest_eq_zero_of_disjoint O scale origin p₀ p₂ Q C z t j hj

end NavierStokes
