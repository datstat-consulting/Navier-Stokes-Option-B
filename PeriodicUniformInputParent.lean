import PeriodicUniformInputActivity
import PeriodicAffineParentRegistry

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 3500000 in
/-- Preassign a first-hit parent for a fixed spatial packet universe. Any
    charged bundle from that universe has that parent strictly before its hit. -/
theorem SolvesOn.exists_uniform_ownership_input_parent
    {T ν r horizon d E : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hh : horizon < T) (hd : 0 < d) (hE : 0 < E)
    (J : Finset OwnershipSpatialSourceIndex)
    (hcap : ∀ t ∈ Icc r horizon, cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E) :
    let P := ownershipInputUniverse J
    ∃ events : Finset FloorTaylorEvent, events.card ≤ 1 ∧
      ∀ {a q : ℝ}, r ≤ a → a < q → q ≤ horizon →
      ∀ K : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ K, z.2 ∈ J) →
      d ^ 2 ≤ ∑ z ∈ K, ‖∫ t in Ioc a q,
        ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 →
      ∃ x ∈ events, x.1 = P ∧ AffineGlobalParent hu r q x := by
  classical
  intro P
  let level := d / (4 * Real.sqrt (max 1 (horizon - r)))
  obtain ⟨hlevel, hactivity⟩ := hu.uniform_ownership_input_activity hr hh hd hE J hcap
  let cutoff := max 1 (∑ n ∈ ownershipInputClusterModes P, frequencyMagnitude n)
  have hcutoff : 1 ≤ cutoff := le_max_left _ _
  have hband (n : WaveVector) (hn : n ∈ ownershipInputClusterModes P) : frequencyMagnitude n ≤ 4 * cutoff := by
    have hn' := Finset.single_le_sum (fun k _ => frequencyMagnitude_nonneg k) hn
    have hsum : (∑ n ∈ ownershipInputClusterModes P, frequencyMagnitude n) ≤ cutoff := le_max_right _ _
    linarith
  by_cases hex : ∃ t ∈ Ioo r horizon, level ≤ hu.ownershipInputClusterPower P t
  · obtain ⟨hne, v, hv, hfirst, hparent⟩ := hu.affineInputCluster_global_parent hr le_rfl hh
      (zero_lt_one.trans_le hcutoff) hlevel P hband hex
    refine ⟨{(P, v)}, by simp, ?_⟩
    intro a q hra haq hqh K hK hmass
    obtain ⟨t, ht, htlevel⟩ := hactivity hra haq hqh K hK hmass
    have hvq : v < q := by
      by_cases hvreset : v = r
      · simpa only [hvreset] using (hra.trans_lt haq)
      · rcases hfirst with h | ⟨_, hprior⟩
        · exact (hvreset h).elim
        · by_contra h
          have htv : t ∈ Ico r v := ⟨hra.trans ht.1.le, ht.2.trans_le (le_of_not_gt h)⟩
          exact (not_le_of_gt (hprior t htv)) htlevel
    refine ⟨(P, v), by simp, rfl, hne, ⟨hv.1, hvq⟩, cutoff, hcutoff, level, hlevel, hfirst, hparent⟩
  · refine ⟨∅, by simp, ?_⟩
    intro a q hra haq hqh K hK hmass
    obtain ⟨t, ht, htlevel⟩ := hactivity hra haq hqh K hK hmass
    exact (hex ⟨t, ⟨hra.trans_lt ht.1, ht.2.trans_le hqh⟩, htlevel⟩).elim

end NavierStokes
