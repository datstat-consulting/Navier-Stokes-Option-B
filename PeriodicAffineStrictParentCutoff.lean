import PeriodicAffineStrictHighParents

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- Rebuild the first-crossing velocity test at any positive cutoff that
    contains the recorded cluster. This uses the recorded crossing level,
    so the test threshold does not depend on the number of cluster modes. -/
theorem AffineStrictParentAtLevel.heatInputVelocityParent_of_cutoff
    {T ν r hit level cutoff : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {x : FloorTaylorEvent}
    (h : AffineStrictParentAtLevel hu r hit level x) (hr : 0 ≤ r) (hhit : hit < T)
    (hcutoff : 0 < cutoff)
    (hband : ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * cutoff) :
    HeatInputVelocityParent u r x.2 cutoff level x.1 := by
  obtain ⟨hne, hx, hlevel, hval, hprior, oldCutoff, hold, holdParent⟩ := h
  have htime : x.2 < T := hx.2.trans hhit
  obtain ⟨v, hv, hsol, hunit, htest, hfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
    hr hx.1.le htime hlevel (by positivity : 0 < 4 * cutoff) x.1 hband hval hprior
  refine ⟨hband, ?_, v, hv, hsol, hunit, htest, hfirst⟩
  exact hval.ge.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans hx.1.le, htime⟩ x.1)

/-- A finite upper bound on all cluster frequencies gives a test with the
    explicit cutoff `max 1 M`, independently of the cluster's cardinality. -/
theorem AffineStrictParentAtLevel.heatInputVelocityParent_of_frequency_bound
    {T ν r hit level M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {x : FloorTaylorEvent}
    (h : AffineStrictParentAtLevel hu r hit level x) (hr : 0 ≤ r) (hhit : hit < T)
    (hband : ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * M) :
    HeatInputVelocityParent u r x.2 (max 1 M) level x.1 := by
  apply h.heatInputVelocityParent_of_cutoff hr hhit (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  intro n hn
  exact (hband n hn).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

end NavierStokes
