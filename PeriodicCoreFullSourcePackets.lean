import PeriodicCoreFullPhysicalSource
import AnnularRecurrentOwnership
import PeriodicCoreDynamicSaturation

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

set_option maxHeartbeats 4000000 in
/-- A charged full physical source test emits a finite ownership packet
    bundle on that same interval. The bundle is selected after the test. -/
theorem SolvesOn.periodicCoreFullPhysicalSource_emits_packets
    {T ν scale origin r s charge M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hcharge : 0 < charge) (hM : 0 ≤ M) (O : Finset WaveVector) (hO : 0 ∉ O)
    (z : ℝ → PeriodicCoreEnergySpace O)
    (hcont : ContinuousOn (periodicCoreFullPhysicalSourceTest O hO scale origin z) (Icc r s))
    (henergy : (∫ t in Ioc r s, ‖periodicCoreFullPhysicalSourceTest O hO scale origin z t‖ ^ 2) ≤ M ^ 2)
    (hwork : charge ≤ |∫ t in Ioc r s,
      (⟪periodicCoreFullPhysicalSourceTest O hO scale origin z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re|) :
    ∃ packets : Finset OwnershipInteractionPacketIndex,
      charge ^ 2 / 2 ≤ M ^ 2 * affineBundleChargeSq hu r s packets := by
  let G := periodicCoreFullPhysicalSourceTest O hO scale origin z
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let μ := ownershipTimeMeasure r s
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let B := max C 0
  have hBa : ∀ᵐ t ∂μ, ‖G t‖ ≤ B := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc r s) from measurableSet_Ioc)] with t ht
    exact (hC t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
  have hG : MemLp G 2 μ := MemLp.of_bound
    ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) B hBa
  have hnormSq : ‖hG.toLp G‖ ^ 2 = ∫ t in Ioc r s, ‖G t‖ ^ 2 := by
    rw [← integral_sq_norm_lp_eq (hG.toLp G)]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with t ht
    rw [ht]
  have hnorm : ‖hG.toLp G‖ ≤ M := le_of_sq_le_sq (hnormSq.trans_le henergy) hM
  have hF := hu.memLp_physicalPeriodicSource hr hs
  have hGI : Integrable (fun t => ⟪G t, F t⟫_ℂ) μ := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hG.toLp G) (hF.toLp F)).congr ?_
    filter_upwards [hG.coeFn_toLp, hF.coeFn_toLp] with t hgt hft
    rw [show hG.toLp G t = G t from hgt, show hF.toLp F t = F t from hft]
  have hreal : (∫ t in Ioc r s, ⟪G t, F t⟫_ℂ).re =
      ∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re := (Complex.reCLM.integral_comp_comm hGI).symm
  have hforce : charge ≤ ‖∫ t in Ioc r s, ⟪G t, F t⟫_ℂ‖ :=
    (hwork.trans_eq (congrArg abs hreal.symm)).trans (Complex.abs_re_le_norm _)
  obtain ⟨packets, _, hmass⟩ := hu.exists_spatially_supported_ownership_packet_charge hr hrs hs hcharge
    (fun _ => True) G hG hnorm (by simp) hforce
  exact ⟨packets, hmass⟩

end NavierStokes
