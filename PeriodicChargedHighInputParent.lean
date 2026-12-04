import PeriodicAffineParentRegistry
import OwnershipResidualInputPower

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- A packet is above the floor only when every mode in its input band
    is above the floor. -/
def ownershipInputPacketAboveFloor (floor : ℝ) (j : OwnershipInputPacketIndex) : Prop :=
  ∀ n ∈ ownershipInputPacketModes j, floor ≤ frequencyMagnitude n

set_option maxHeartbeats 4000000 in
/-- If every charged interaction has an above-floor input, one input slot
    carries at least half the stated charge threshold and has an earlier
    above-floor parent. -/
theorem SolvesOn.exists_aboveFloor_parent_of_charged_pairs
    {T ν a q d W floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ha : 0 ≤ a) (haq : a < q) (hq : q < T)
    (hd : 0 < d) (hW : 0 < W) (Q : Finset OwnershipInteractionPacketIndex)
    (hhigh : ∀ z ∈ Q, ownershipInputPacketAboveFloor floor z.2.1 ∨
      ownershipInputPacketAboveFloor floor z.2.2)
    (hbudget : (∫ t in Ioc a q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W)
    (hmass : d ^ 2 ≤ ∑ z ∈ Q, ‖∫ t in Ioc a q,
      ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) :
    ∃ second : Bool, ∃ P ⊆ Q,
      (∀ z ∈ P, ownershipInputPacketAboveFloor floor (if second then z.2.2 else z.2.1)) ∧
      d ^ 2 / 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc a q,
        ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
      ∃ v : ℝ, let H := P.image fun z => if second then z.2.2 else z.2.1
        (∀ n ∈ ownershipInputClusterModes H, floor ≤ frequencyMagnitude n) ∧
        AffineGlobalParent hu a q (H, v) := by
  classical
  let mass (z : OwnershipInteractionPacketIndex) := ‖∫ t in Ioc a q,
    ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2
  let Q₀ := Q.filter fun z => ownershipInputPacketAboveFloor floor z.2.1
  let Q₁ := Q \ Q₀
  let small := d / Real.sqrt 2
  have hsmall : 0 < small := by dsimp only [small]; positivity
  have hhalf : small ^ 2 = d ^ 2 / 2 := by
    dsimp only [small]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  change d ^ 2 ≤ ∑ z ∈ Q, mass z at hmass
  have hselect : ∃ second : Bool, ∃ P ⊆ Q, small ^ 2 ≤ (∑ z ∈ P, mass z) ∧
      ∀ z ∈ P, ownershipInputPacketAboveFloor floor (if second then z.2.2 else z.2.1) := by
    by_cases hleft : small ^ 2 ≤ ∑ z ∈ Q₀, mass z
    · exact ⟨false, Q₀, Finset.filter_subset _ _, hleft, fun z hz => (Finset.mem_filter.mp hz).2⟩
    · have hsplit : (∑ z ∈ Q₁, mass z) + ∑ z ∈ Q₀, mass z = ∑ z ∈ Q, mass z :=
        Finset.sum_sdiff (Finset.filter_subset _ _)
      refine ⟨true, Q₁, Finset.sdiff_subset, by linarith only [hhalf, hsplit, hmass, lt_of_not_ge hleft], ?_⟩
      intro z hz
      obtain ⟨hzQ, hz₀⟩ := Finset.mem_sdiff.mp hz
      exact (hhigh z hzQ).resolve_left fun h => hz₀ (Finset.mem_filter.mpr ⟨hzQ, h⟩)
  obtain ⟨second, P, hPQ, hPmass, hPfloor⟩ := hselect
  let high (z : OwnershipInteractionPacketIndex) := if second then z.2.2 else z.2.1
  let opp (z : OwnershipInteractionPacketIndex) := if second then z.2.1 else z.2.2
  let H := P.image high
  let L := P.image opp
  have hfloor (n : WaveVector) (hn : n ∈ ownershipInputClusterModes H) : floor ≤ frequencyMagnitude n := by
    obtain ⟨j, hj, hn'⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact hPfloor z hz n hn'
  have hcap := (hu.integral_ownershipInputClusterPower_le_gradient ha hq L 0).trans hbudget
  obtain ⟨t, ht, htlevel⟩ := hu.exists_earlier_ownership_residual_input_power_of_integral
    ha haq hq hsmall hW P L H second
    (fun z hz => Finset.mem_image_of_mem opp hz) (fun z hz => Finset.mem_image_of_mem high hz) hcap hPmass
  let level := small ^ 2 / (2 * W)
  let cutoff := max 1 (∑ n ∈ ownershipInputClusterModes H, frequencyMagnitude n)
  have hlevel : 0 < level := by dsimp only [level]; positivity
  have hcutoff : 1 ≤ cutoff := le_max_left _ _
  have hband (n : WaveVector) (hn : n ∈ ownershipInputClusterModes H) : frequencyMagnitude n ≤ 4 * cutoff := by
    have hn' := Finset.single_le_sum (fun k _ => frequencyMagnitude_nonneg k) hn
    have hsum : (∑ n ∈ ownershipInputClusterModes H, frequencyMagnitude n) ≤ cutoff := le_max_right _ _
    linarith
  obtain ⟨hne, v, hv, hfirst, hparent⟩ := hu.affineInputCluster_global_parent ha le_rfl hq
    (zero_lt_one.trans_le hcutoff) hlevel H hband ⟨t, ht, htlevel⟩
  refine ⟨second, P, hPQ, hPfloor, ?_, v, hfloor, ?_⟩
  · simpa only [hhalf] using hPmass
  · exact ⟨hne, hv, cutoff, hcutoff, level, hlevel, hfirst, hparent⟩

end NavierStokes
