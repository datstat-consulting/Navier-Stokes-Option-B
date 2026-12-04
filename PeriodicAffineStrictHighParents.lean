import PeriodicAffineParentActivityLevel
import PeriodicUniformClusterParents

open Filter MeasureTheory Set

namespace NavierStokes

/-- A first input-cluster crossing strictly after reset, with its fixed
    activity level and associated normalized velocity test. -/
def AffineStrictParentAtLevel {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (r hit level : ℝ) (x : FloorTaylorEvent) : Prop :=
  x.1.Nonempty ∧ x.2 ∈ Ioo r hit ∧ 0 < level ∧
    hu.ownershipInputClusterPower x.1 x.2 = level ∧
    (∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < level) ∧
    ∃ cutoff ≥ (1 : ℝ), HeatInputVelocityParent u r x.2 cutoff level x.1

theorem AffineStrictParentAtLevel.toGlobalParent
    {T ν r hit level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {x : FloorTaylorEvent}
    (h : AffineStrictParentAtLevel hu r hit level x) : AffineGlobalParent hu r hit x := by
  obtain ⟨hne, hv, hlevel, hcross, hfirst, cutoff, hcutoff, hparent⟩ := h
  exact ⟨hne, ⟨hv.1.le, hv.2⟩, cutoff, hcutoff, level, hlevel, Or.inr ⟨hcross, hfirst⟩, hparent⟩

set_option maxHeartbeats 6000000 in
/-- At a fixed regular reset, sufficiently high root floors give a finite
    preassigned list of strict first-crossing parents at one fixed level. -/
theorem SolvesOn.exists_uniform_strict_highCluster_parents
    {T ν r level : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T) (hlevel : 0 < level) :
    ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ, ∀ horizon < T, ∀ U : Finset OwnershipInputPacketIndex,
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, r < x.2 ∧
        ∀ n ∈ ownershipInputClusterModes x.1, RecurrentBlockBandExit.heatInputFloor a ≤ frequencyMagnitude n) ∧
      ∀ H ⊆ U,
        (∀ n ∈ ownershipInputClusterModes H, RecurrentBlockBandExit.heatInputFloor a ≤ frequencyMagnitude n) →
      ∀ {q : ℝ}, q ≤ horizon →
        (∃ t ∈ Ioo r q, level ≤ hu.ownershipInputClusterPower H t) →
        ∃ x ∈ events, x.1 = H ∧ AffineStrictParentAtLevel hu r q level x := by
  classical
  obtain ⟨Λ, hΛ, hreset⟩ := hu.exists_uniform_heatFloor_reset_small hr hlevel
  refine ⟨Λ, hΛ, ?_⟩
  intro a ha horizon hh U
  let floor := RecurrentBlockBandExit.heatInputFloor a
  have hsingle (H : Finset OwnershipInputPacketIndex) : ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, x.1 = H ∧ r < x.2 ∧
        ∀ n ∈ ownershipInputClusterModes H, floor ≤ frequencyMagnitude n) ∧
      ∀ {q : ℝ}, q ≤ horizon →
        (∀ n ∈ ownershipInputClusterModes H, floor ≤ frequencyMagnitude n) →
        (∃ t ∈ Ioo r q, level ≤ hu.ownershipInputClusterPower H t) →
        ∃ x ∈ events, x.1 = H ∧ AffineStrictParentAtLevel hu r q level x := by
    let cutoff := max 1 (∑ n ∈ ownershipInputClusterModes H, frequencyMagnitude n)
    have hcutoff : 1 ≤ cutoff := le_max_left _ _
    have hband (n : WaveVector) (hn : n ∈ ownershipInputClusterModes H) : frequencyMagnitude n ≤ 4 * cutoff := by
      have hn' := Finset.single_le_sum (fun k _ => frequencyMagnitude_nonneg k) hn
      have hsum : (∑ n ∈ ownershipInputClusterModes H, frequencyMagnitude n) ≤ cutoff := le_max_right _ _
      linarith
    by_cases hhigh : ∀ n ∈ ownershipInputClusterModes H, floor ≤ frequencyMagnitude n
    · by_cases hex : ∃ t ∈ Ioo r horizon, level ≤ hu.ownershipInputClusterPower H t
      · have hresetH : hu.ownershipInputClusterPower H r < level := hreset a ha H hhigh
        obtain ⟨hne, v, hv, hcross, hfirst, hparent⟩ := hu.affineInputCluster_strict_parent
          hr.1 le_rfl hh (zero_lt_one.trans_le hcutoff) hlevel H hband hresetH hex
        refine ⟨{(H, v)}, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_singleton] at hx
          subst x
          exact ⟨rfl, hv.1, hhigh⟩
        · intro q hqh _ hactivity
          obtain ⟨t, ht, htlevel⟩ := hactivity
          have hvq : v < q := by
            by_contra h
            have htv : t ∈ Ico r v := ⟨ht.1.le, ht.2.trans_le (le_of_not_gt h)⟩
            exact (not_le_of_gt (hfirst t htv)) htlevel
          exact ⟨(H, v), by simp, rfl, hne, ⟨hv.1, hvq⟩, hlevel, hcross, hfirst, cutoff, hcutoff, hparent⟩
      · refine ⟨∅, by simp, ?_⟩
        intro q hqh _ hactivity
        obtain ⟨t, ht, htlevel⟩ := hactivity
        exact (hex ⟨t, ⟨ht.1, ht.2.trans_le hqh⟩, htlevel⟩).elim
    · refine ⟨∅, by simp, ?_⟩
      intro q hqh hhigh' hactivity
      exact (hhigh hhigh').elim
  let parents (H : Finset OwnershipInputPacketIndex) := Classical.choose (hsingle H)
  have hparents (H : Finset OwnershipInputPacketIndex) := Classical.choose_spec (hsingle H)
  let events := U.powerset.biUnion parents
  refine ⟨events, ?_, ?_⟩
  · intro x hx
    obtain ⟨H, hHU, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hcluster, htime, hhigh⟩ := (hparents H).1 x hx
    exact ⟨htime, by simpa only [hcluster] using hhigh⟩
  · intro H hHU hhigh q hqh hactivity
    obtain ⟨x, hx, hcluster, hparent⟩ := (hparents H).2 hqh hhigh hactivity
    exact ⟨x, Finset.mem_biUnion.mpr ⟨H, Finset.mem_powerset.mpr hHU, hx⟩, hcluster, hparent⟩

end NavierStokes
