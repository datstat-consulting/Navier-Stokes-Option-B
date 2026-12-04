import PeriodicAffineStrictTruncatedParents

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 9000000 in
/-- A bundle charged on a subinterval selects a strict parent from the
    registry at the original reset. The parent may precede the subinterval. -/
theorem SolvesOn.exists_uniform_strict_owned_charged_parents
    {T ν r d W : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T)
    (hd : 0 < d) (hW : 0 < W) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ, ∀ horizon < T,
    ∀ U : Finset OwnershipInputPacketIndex,
    (∀ start q : ℝ, r ≤ start → start < q → q ≤ horizon →
      (∫ t in Ioc start q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W) →
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1,
        RecurrentBlockBandExit.heatInputFloor a ≤ frequencyMagnitude n) ∧
      ∀ start q : ℝ, r ≤ start → start < q → q ≤ horizon →
      ∀ (Q : Finset OwnershipInteractionPacketIndex) (M : ℝ),
      (∀ z ∈ Q, z.2.1 ∈ U ∧ z.2.2 ∈ U) →
      (∀ z ∈ Q, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor a) z.2.1 ∨
        ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor a) z.2.2) →
      (∀ z ∈ Q, ∀ second : Bool,
        (ownershipInputPacketModes (if second then z.2.2 else z.2.1) ∩ annularCutoffModes M).Nonempty) →
      d ^ 2 ≤ affineBundleChargeSq hu start q Q →
      ∃ second : Bool, ∃ P ⊆ Q,
        (∀ z ∈ P, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor a)
          (if second then z.2.2 else z.2.1)) ∧
        d ^ 2 / 2 ≤ affineBundleChargeSq hu start q P ∧
        ∃ x ∈ events, x.1 = P.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineStrictParentAtLevel hu r q level x ∧
          ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * M := by
  classical
  let small := d / Real.sqrt 2
  let level := small ^ 2 / (2 * W)
  have hsmall : 0 < small := by dsimp only [small]; positivity
  have hlevel : 0 < level := by dsimp only [level]; positivity
  have hhalf : small ^ 2 = d ^ 2 / 2 := by
    dsimp only [small]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨Λ, hΛ, hstrict⟩ := hu.exists_uniform_strict_highCluster_parents hr hlevel
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro a ha horizon hh U hbudget
  obtain ⟨events, hevents, hparents⟩ := hstrict a ha horizon hh U
  refine ⟨events, hevents, ?_⟩
  intro start q hrstart hstartq hqh Q M hQ hhigh hcut hmass
  have hstart0 : 0 ≤ start := hr.1.trans hrstart
  have hqT : q < T := hqh.trans_lt hh
  obtain ⟨second, P, hPQ, hPfloor, hPmass, v, hfloor, _⟩ :=
    hu.exists_aboveFloor_parent_of_charged_pairs hstart0 hstartq hqT hd hW Q hhigh
      (hbudget start q hrstart hstartq hqh) hmass
  let high (z : OwnershipInteractionPacketIndex) := if second then z.2.2 else z.2.1
  let opp (z : OwnershipInteractionPacketIndex) := if second then z.2.1 else z.2.2
  let H := P.image high
  let L := P.image opp
  have hHU : H ⊆ U := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    have hzU := hQ z (hPQ hz)
    cases second
    · exact hzU.1
    · exact hzU.2
  have hcap := (hu.integral_ownershipInputClusterPower_le_gradient hstart0 hqT L 0).trans
    (hbudget start q hrstart hstartq hqh)
  have hmass' : small ^ 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc start q,
      ⟪ownershipInteractionPacketAtom (r := start) (s := q) z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
    simpa only [hhalf] using hPmass
  obtain ⟨t, ht, htlevel⟩ := hu.exists_earlier_ownership_residual_input_power_of_integral
    hstart0 hstartq hqT hsmall hW P L H second
    (fun z hz => Finset.mem_image_of_mem opp hz) (fun z hz => Finset.mem_image_of_mem high hz) hcap hmass'
  obtain ⟨x, hx, hcluster, hstrictParent⟩ := hparents H hHU hfloor hqh
    ⟨t, ⟨hrstart.trans_lt ht.1, ht.2⟩, htlevel⟩
  refine ⟨second, P, hPQ, hPfloor, hPmass, x, hx, hcluster, hstrictParent, ?_⟩
  intro n hn
  rw [hcluster] at hn
  obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
  exact ownershipInputPacket_frequency_le_of_cutoff_overlap (hcut z (hPQ hz) second) hnj

end NavierStokes
