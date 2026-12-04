import PeriodicAffineStrictHighParents
import PeriodicChargedHighInputParent

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 7000000 in
/-- Charged high-input bundles select a preassigned strict parent at one
    root-independent activity level, after a fixed regular reset. -/
theorem SolvesOn.exists_uniform_strict_charged_highParents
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
      ∀ q ∈ Ioc r horizon, ∀ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2.1 ∈ U ∧ z.2.2 ∈ U) →
      (∀ z ∈ Q, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor a) z.2.1 ∨
        ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor a) z.2.2) →
      d ^ 2 ≤ affineBundleChargeSq hu r q Q →
      ∃ second : Bool, ∃ P ⊆ Q,
        (∀ z ∈ P, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor a)
          (if second then z.2.2 else z.2.1)) ∧
        d ^ 2 / 2 ≤ affineBundleChargeSq hu r q P ∧
        ∃ x ∈ events, x.1 = P.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineStrictParentAtLevel hu r q level x := by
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
  intro q hq Q hQ hhigh hmass
  obtain ⟨second, P, hPQ, hPfloor, hPmass, v, hfloor, _⟩ :=
    hu.exists_aboveFloor_parent_of_charged_pairs hr.1 hq.1 (hq.2.trans_lt hh) hd hW Q hhigh (hbudget q hq) hmass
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
  have hcap := (hu.integral_ownershipInputClusterPower_le_gradient hr.1 (hq.2.trans_lt hh) L 0).trans (hbudget q hq)
  have hmass' : small ^ 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc r q,
      ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
    simpa only [hhalf] using hPmass
  obtain ⟨t, ht, htlevel⟩ := hu.exists_earlier_ownership_residual_input_power_of_integral
    hr.1 hq.1 (hq.2.trans_lt hh) hsmall hW P L H second
    (fun z hz => Finset.mem_image_of_mem opp hz) (fun z hz => Finset.mem_image_of_mem high hz) hcap hmass'
  obtain ⟨x, hx, hcluster, hstrictParent⟩ := hparents H hHU hfloor hq.2 ⟨t, ht, htlevel⟩
  exact ⟨second, P, hPQ, hPfloor, hPmass, x, hx, hcluster, hstrictParent⟩

end NavierStokes
