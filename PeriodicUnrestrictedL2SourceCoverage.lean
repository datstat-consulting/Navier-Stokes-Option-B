import PeriodicUnrestrictedL2SourceRegistry

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- One preassigned spatial list covers every charged L² source test with
    the given norm budget on any subinterval of a regular prefix. -/
def UnrestrictedPhysicalL2SourceCoverage {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (horizon charge bound : ℝ) (J : Finset OwnershipSpatialSourceIndex) : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ horizon →
  ∀ (G : ℝ → PhysicalPeriodicSource) (hG : MemLp G 2 (ownershipTimeMeasure a b)),
    ‖hG.toLp G‖ ≤ bound →
    charge ≤ |∫ t in Ioc a b, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ P, j.2 ∈ J) ∧ (charge / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu a b P

theorem SolvesOn.exists_unrestrictedPhysicalL2SourceCoverage
    {T ν horizon charge bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hhorizon : horizon < T)
    (hcharge : 0 < charge) (hbound : 0 < bound) :
    ∃ J : Finset OwnershipSpatialSourceIndex, UnrestrictedPhysicalL2SourceCoverage hu horizon charge bound J :=
  hu.exists_unrestrictedPhysicalSource_L2_packet_registry hhorizon hcharge hbound

/-- A continuous source test with an integrated energy bound can be fed to
    the L² registry using the same preassigned spatial labels. -/
theorem SolvesOn.unrestrictedPhysicalL2SourceCoverage_of_continuous
    {T ν horizon charge bound a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (J : Finset OwnershipSpatialSourceIndex)
    (hcoverage : UnrestrictedPhysicalL2SourceCoverage hu horizon charge bound J)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ horizon) (hbound : 0 ≤ bound)
    (G : ℝ → PhysicalPeriodicSource) (hcont : ContinuousOn G (Icc a b))
    (henergy : (∫ t in Ioc a b, ‖G t‖ ^ 2) ≤ bound ^ 2)
    (hwork : charge ≤ |∫ t in Ioc a b, (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re|) :
    ∃ P : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ P, j.2 ∈ J) ∧ (charge / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu a b P := by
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
  exact hcoverage ha hab hb G hG hnorm hwork

end NavierStokes
