import AffineFrameFrontier

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

set_option maxHeartbeats 5000000 in
/-- The periodic low-frequency velocity is continuous along a regular
    moving center on any compact clock interval. -/
theorem SolvesOn.continuousOn_periodicLowFrequencyVelocityAlongCenter
    {T ν origin M r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s) (scale : ℝˣ) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hc : ContinuousOn center (Icc r s)) :
    ContinuousOn (fun t => periodicLowFrequencyVelocity M
      (fun x => u (x, physicalTime scale origin t)) (center t)) (Icc r s) := by
  let clock := physicalTime scale origin
  let σ := (scale : ℝ)⁻¹ ^ 2
  let U (z : Space × ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, z.2)) z.1
  have hσ : 0 ≤ σ := sq_nonneg _
  have hs₀ : clock s ∈ Ico 0 T := hclock ⟨hrs, le_rfl⟩
  have hclock' : MapsTo clock (Icc r s) (Icc 0 (clock s)) := by
    intro t ht
    refine ⟨(hclock ht).1, ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left ht.2 hσ) le_rfl
  obtain ⟨B, hB, hLip⟩ := hu.exists_periodicLowFrequencyVelocity_lipschitz_bounds hν hM
  have hU : ContinuousOn U ((univ : Set Space) ×ˢ Icc 0 (clock s)) := by
    refine continuousOn_prod_of_continuousOn_lipschitzOnWith U ⟨B, zero_le_one.trans hB⟩ ?_ ?_
    · intro x _
      exact (hu.continuousOn_periodicLowFrequencyVelocity_and_fderiv hs₀.2 x).1
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      simpa only [dist_eq_norm] using (hLip t ⟨ht.1, ht.2.trans_lt hs₀.2⟩ y x).2.2.1
  have hClockCont : ContinuousOn clock (Icc r s) := fun t _ =>
    (physicalTime_hasDerivAt scale origin t).continuousAt.continuousWithinAt
  let path (t : ℝ) := (center t, clock t)
  have hpath : ContinuousOn path (Icc r s) := hc.prodMk hClockCont
  have hpathMap : MapsTo path (Icc r s) ((univ : Set Space) ×ˢ Icc 0 (clock s)) :=
    fun _ ht => ⟨mem_univ _, hclock' ht⟩
  have hcomp : ContinuousOn (U ∘ path) (Icc r s) := hU.comp hpath hpathMap
  simpa only [U, path, Function.comp_def, clock] using hcomp

end NavierStokes
