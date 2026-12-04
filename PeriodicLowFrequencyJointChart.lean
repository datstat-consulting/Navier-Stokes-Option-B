import PeriodicLowFrequencyCenterContinuity

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 6000000 in
/-- The low-frequency velocity is jointly continuous along any continuous
    space-time chart on a regular compact clock interval. -/
theorem SolvesOn.continuousOn_periodicLowFrequencyVelocityAlongChart
    {T ν origin M a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b) (scale : ℝˣ)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (X : ℝ × V → Space) (hX : ContinuousOn X (Icc a b ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × V => periodicLowFrequencyVelocity M
      (fun x => u (x, physicalTime scale origin z.1)) (X z)) (Icc a b ×ˢ univ) := by
  let clock := physicalTime scale origin
  let σ := (scale : ℝ)⁻¹ ^ 2
  let U (z : Space × ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, z.2)) z.1
  have hσ : 0 ≤ σ := sq_nonneg _
  have hb : clock b ∈ Ico 0 T := hclock ⟨hab, le_rfl⟩
  have hclock' : MapsTo clock (Icc a b) (Icc 0 (clock b)) := by
    intro t ht
    refine ⟨(hclock ht).1, ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left ht.2 hσ) le_rfl
  obtain ⟨B, hB, hLip⟩ := hu.exists_periodicLowFrequencyVelocity_lipschitz_bounds hν hM
  have hU : ContinuousOn U ((univ : Set Space) ×ˢ Icc 0 (clock b)) := by
    refine continuousOn_prod_of_continuousOn_lipschitzOnWith U ⟨B, zero_le_one.trans hB⟩ ?_ ?_
    · intro x _
      exact (hu.continuousOn_periodicLowFrequencyVelocity_and_fderiv hb.2 x).1
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      simpa only [dist_eq_norm] using (hLip t ⟨ht.1, ht.2.trans_lt hb.2⟩ y x).2.2.1
  have hClockCont : Continuous clock :=
    continuous_iff_continuousAt.mpr fun t => (physicalTime_hasDerivAt scale origin t).continuousAt
  let path (q : ℝ × V) := (X q, clock q.1)
  have hpath : ContinuousOn path (Icc a b ×ˢ univ) :=
    hX.prodMk (hClockCont.comp_continuousOn continuous_fst.continuousOn)
  have hpathMap : MapsTo path (Icc a b ×ˢ univ) ((univ : Set Space) ×ˢ Icc 0 (clock b)) :=
    fun _ ht => ⟨mem_univ _, hclock' ht.1⟩
  have hcomp : ContinuousOn (U ∘ path) (Icc a b ×ˢ univ) := hU.comp hpath hpathMap
  simpa only [U, path, Function.comp_def, clock] using hcomp

end NavierStokes
