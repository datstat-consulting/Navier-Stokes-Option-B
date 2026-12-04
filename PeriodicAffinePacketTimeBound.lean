import PeriodicDynamicAffineParents

open MeasureTheory Set

namespace NavierStokes

/-- A pointwise packet-source bound on the physical interval gives one
    time-integrated bound for every earlier stopping time. -/
theorem norm_ownershipTime_toLp_le_of_pointwise
    {origin finish ceiling C : ℝ} (horigin : 0 ≤ origin)
    (hstart : origin ≤ finish) (hfinish : finish ≤ ceiling) (hC : 0 ≤ C)
    {g : ℝ → PhysicalPeriodicSource}
    (hg : MemLp g 2 (ownershipTimeMeasure origin finish))
    (hpoint : ∀ q ∈ Ioc origin finish, ‖g q‖ ≤ C) :
    ‖hg.toLp g‖ ≤ C * Real.sqrt (max 0 ceiling) := by
  by_cases heq : origin = finish
  · subst finish
    have hzero : ownershipTimeMeasure origin origin = 0 := by simp [ownershipTimeMeasure]
    rw [Lp.norm_toLp, hzero]
    simp
    positivity
  · have hlt : origin < finish := lt_of_le_of_ne hstart heq
    have hae : ∀ᵐ q ∂ownershipTimeMeasure origin finish, ‖g q‖ ≤ C := by
      filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc origin finish) from measurableSet_Ioc)] with q hq
      exact hpoint q hq
    refine (norm_toLp_annularSource_le hlt hC hg hae).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC
    linarith [le_max_right (0 : ℝ) ceiling]

end NavierStokes
