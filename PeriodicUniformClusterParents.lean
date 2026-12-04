import PeriodicAffineParentRegistry

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 4500000 in
/-- A finite family of input labels has preassigned first-hit parents for
    every cluster that becomes active above one fixed level. -/
theorem SolvesOn.exists_uniform_cluster_activity_parents
    {T ν r horizon level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hh : horizon < T) (hlevel : 0 < level)
    (U : Finset OwnershipInputPacketIndex) :
    ∃ events : Finset FloorTaylorEvent,
      ∀ H ⊆ U, ∀ {q : ℝ}, q ≤ horizon →
        (∃ t ∈ Ioo r q, level ≤ hu.ownershipInputClusterPower H t) →
        ∃ x ∈ events, x.1 = H ∧ AffineGlobalParent hu r q x := by
  classical
  have hsingle (H : Finset OwnershipInputPacketIndex) : ∃ events : Finset FloorTaylorEvent,
      ∀ {q : ℝ}, q ≤ horizon →
        (∃ t ∈ Ioo r q, level ≤ hu.ownershipInputClusterPower H t) →
        ∃ x ∈ events, x.1 = H ∧ AffineGlobalParent hu r q x := by
    let cutoff := max 1 (∑ n ∈ ownershipInputClusterModes H, frequencyMagnitude n)
    have hcutoff : 1 ≤ cutoff := le_max_left _ _
    have hband (n : WaveVector) (hn : n ∈ ownershipInputClusterModes H) : frequencyMagnitude n ≤ 4 * cutoff := by
      have hn' := Finset.single_le_sum (fun k _ => frequencyMagnitude_nonneg k) hn
      have hsum : (∑ n ∈ ownershipInputClusterModes H, frequencyMagnitude n) ≤ cutoff := le_max_right _ _
      linarith
    by_cases hex : ∃ t ∈ Ioo r horizon, level ≤ hu.ownershipInputClusterPower H t
    · obtain ⟨hne, v, hv, hfirst, hparent⟩ := hu.affineInputCluster_global_parent hr le_rfl hh
        (zero_lt_one.trans_le hcutoff) hlevel H hband hex
      refine ⟨{(H, v)}, ?_⟩
      intro q hqh hactivity
      obtain ⟨t, ht, htlevel⟩ := hactivity
      have hvq : v < q := by
        by_cases hvreset : v = r
        · simpa only [hvreset] using (ht.1.trans ht.2)
        · rcases hfirst with h | ⟨_, hprior⟩
          · exact (hvreset h).elim
          · by_contra h
            have htv : t ∈ Ico r v := ⟨ht.1.le, ht.2.trans_le (le_of_not_gt h)⟩
            exact (not_le_of_gt (hprior t htv)) htlevel
      exact ⟨(H, v), by simp, rfl, hne, ⟨hv.1, hvq⟩, cutoff, hcutoff, level, hlevel, hfirst, hparent⟩
    · refine ⟨∅, ?_⟩
      intro q hqh hactivity
      obtain ⟨t, ht, htlevel⟩ := hactivity
      exact (hex ⟨t, ⟨ht.1, ht.2.trans_le hqh⟩, htlevel⟩).elim
  let parents (H : Finset OwnershipInputPacketIndex) := Classical.choose (hsingle H)
  have hparents (H : Finset OwnershipInputPacketIndex) : ∀ {q : ℝ}, q ≤ horizon →
      (∃ t ∈ Ioo r q, level ≤ hu.ownershipInputClusterPower H t) →
      ∃ x ∈ parents H, x.1 = H ∧ AffineGlobalParent hu r q x := Classical.choose_spec (hsingle H)
  let events := U.powerset.biUnion parents
  refine ⟨events, ?_⟩
  intro H hHU q hqh hactivity
  obtain ⟨x, hx, hcluster, hparent⟩ := hparents H hqh hactivity
  exact ⟨x, Finset.mem_biUnion.mpr ⟨H, Finset.mem_powerset.mpr hHU, hx⟩, hcluster, hparent⟩

end NavierStokes
