import PeriodicHighOutputSourceRegistry

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- A continuous output-separated test can use the L² registry with its
    integrated energy bound. -/
theorem SolvesOn.highOutputPhysicalL2SourceCoverage_of_continuous
    {T ν horizon charge bound a b floor lower : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (J : Finset OwnershipSpatialSourceIndex)
    (hcoverage : HighOutputPhysicalL2SourceCoverage hu horizon charge bound J)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ horizon) (hbound : 0 ≤ bound)
    (hfloor : 0 < floor) (hgap : 8 * floor ≤ lower)
    (O : Finset WaveVector) (hO : ∀ k ∈ O, lower ≤ frequencyMagnitude k)
    (G : ℝ → PhysicalPeriodicSource) (hcont : ContinuousOn G (Icc a b))
    (henergy : (∫ t in Ioc a b, ‖G t‖ ^ 2) ≤ bound ^ 2)
    (hsupport : ∀ t ∈ Ioc a b, ∀ i : PeriodicSourceIndex, i.1.1 + i.2.1 ∉ O →
      physicalPeriodicSourceBasis.repr (G t) i = 0)
    (hwork : charge ≤ |∫ t in Ioc a b, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re|) :
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ P, j.2 ∈ J ∧ (ownershipInputPacketAboveFloor floor j.2.1 ∨
        ownershipInputPacketAboveFloor floor j.2.2)) ∧
      (charge / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu a b P := by
  let μ := ownershipTimeMeasure a b
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let B := max C 0
  have hBa : ∀ᵐ t ∂μ, ‖G t‖ ≤ B := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc a b) from measurableSet_Ioc)] with t ht
    exact (hC t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
  have hG : MemLp G 2 μ := MemLp.of_bound
    ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) B hBa
  have hnormSq : ‖hG.toLp G‖ ^ 2 = ∫ t in Ioc a b, ‖G t‖ ^ 2 := by
    rw [← integral_sq_norm_lp_eq (hG.toLp G)]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with t ht
    rw [ht]
  have hnorm : ‖hG.toLp G‖ ≤ bound := le_of_sq_le_sq (hnormSq.trans_le henergy) hbound
  exact hcoverage ha hab hb hfloor hgap O hO G hG hnorm hsupport hwork

end NavierStokes
