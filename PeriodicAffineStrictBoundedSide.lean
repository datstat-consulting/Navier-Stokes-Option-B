import PeriodicAffineStrictChargedParents
import AnnularRecurrentOwnership

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 7000000 in
/-- A charged bundle whose specified input side is above the root floor and
    meets a cutoff produces a preassigned strict parent in that same band.
    The activity level and the root threshold are chosen before the prefix,
    the input universe, the bundle, and the choice of side. -/
theorem SolvesOn.exists_uniform_strict_boundedSide_parents
    {T ν r d W : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T)
    (hd : 0 < d) (hW : 0 < W) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ, ∀ horizon < T,
    ∀ U : Finset OwnershipInputPacketIndex,
    (∀ q ∈ Ioc r horizon,
      (∫ t in Ioc r q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W) →
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor a ≤ frequencyMagnitude n) ∧
      ∀ q ∈ Ioc r horizon, ∀ (second : Bool) (Q : Finset OwnershipInteractionPacketIndex) (M : ℝ),
      (∀ z ∈ Q, z.2.1 ∈ U ∧ z.2.2 ∈ U) →
      (∀ z ∈ Q, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor a)
        (if second then z.2.2 else z.2.1)) →
      (∀ z ∈ Q, (ownershipInputPacketModes (if second then z.2.2 else z.2.1) ∩
        annularCutoffModes M).Nonempty) →
      d ^ 2 ≤ affineBundleChargeSq hu r q Q →
      ∃ x ∈ events, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
        AffineStrictParentAtLevel hu r q level x ∧
        ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * M := by
  classical
  let level := d ^ 2 / (2 * W)
  have hlevel : 0 < level := by dsimp only [level]; positivity
  obtain ⟨Λ, hΛ, hstrict⟩ := hu.exists_uniform_strict_highCluster_parents hr hlevel
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro a ha horizon hh U hbudget
  obtain ⟨events, hevents, hparents⟩ := hstrict a ha horizon hh U
  refine ⟨events, hevents, ?_⟩
  intro q hq second Q M hQ hfloor hcut hmass
  let high (z : OwnershipInteractionPacketIndex) := if second then z.2.2 else z.2.1
  let opp (z : OwnershipInteractionPacketIndex) := if second then z.2.1 else z.2.2
  let H := Q.image high
  let L := Q.image opp
  have hHU : H ⊆ U := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    have hzU := hQ z hz
    cases second
    · exact hzU.1
    · exact hzU.2
  have hHfloor : ∀ n ∈ ownershipInputClusterModes H,
      RecurrentBlockBandExit.heatInputFloor a ≤ frequencyMagnitude n := by
    intro n hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact hfloor z hz n hnj
  have hHcut : ∀ n ∈ ownershipInputClusterModes H, frequencyMagnitude n ≤ 4 * M := by
    intro n hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact ownershipInputPacket_frequency_le_of_cutoff_overlap (hcut z hz) hnj
  have hcap := (hu.integral_ownershipInputClusterPower_le_gradient hr.1 (hq.2.trans_lt hh) L 0).trans (hbudget q hq)
  have hmass' : d ^ 2 ≤ ∑ z ∈ Q, ‖∫ t in Ioc r q,
      ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := hmass
  obtain ⟨t, ht, htlevel⟩ := hu.exists_earlier_ownership_residual_input_power_of_integral
    hr.1 hq.1 (hq.2.trans_lt hh) hd hW Q L H second
    (fun z hz => Finset.mem_image_of_mem opp hz) (fun z hz => Finset.mem_image_of_mem high hz) hcap hmass'
  obtain ⟨x, hx, hxH, hparent⟩ := hparents H hHU hHfloor hq.2 ⟨t, ht, htlevel⟩
  refine ⟨x, hx, hxH, hparent, ?_⟩
  simpa only [hxH] using hHcut

end NavierStokes
