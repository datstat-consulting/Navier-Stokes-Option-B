import PeriodicUniformClusterParents
import PeriodicHighLowEnergyBudget

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 5000000 in
/-- Preassign above-floor first-hit parents before choosing a subinterval
    or its charged interaction bundle. -/
theorem SolvesOn.exists_uniform_aboveFloor_parents_on_subintervals
    {T ν r horizon d floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r) (hh : horizon < T)
    (hd : 0 < d) (U : Finset OwnershipInputPacketIndex) :
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ {a q : ℝ}, r ≤ a → a < q → q ≤ horizon → ∀ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2.1 ∈ U ∧ z.2.2 ∈ U) →
      (∀ z ∈ Q, ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2) →
      d ^ 2 ≤ ∑ z ∈ Q, ‖∫ t in Ioc a q,
        ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 →
      ∃ second : Bool, ∃ P ⊆ Q,
        d ^ 2 / 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc a q,
          ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
        ∃ x ∈ events, x.1 = P.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineGlobalParent hu r q x := by
  classical
  let W := 1 + (cellEnergy 0 u₀ / 2) / ν
  let small := d / Real.sqrt 2
  let level := small ^ 2 / (2 * W)
  have henergy : 0 ≤ cellEnergy 0 u₀ := cellEnergy_nonneg 0 u₀
  have hW : 0 < W := by dsimp only [W]; positivity
  have hsmall : 0 < small := by dsimp only [small]; positivity
  have hlevel : 0 < level := by dsimp only [level]; positivity
  have hhalf : small ^ 2 = d ^ 2 / 2 := by
    dsimp only [small]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨allEvents, hparents⟩ := hu.exists_uniform_cluster_activity_parents hr hh hlevel U
  let events := allEvents.filter fun x => ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n
  refine ⟨events, ?_, ?_⟩
  · intro x hx n hn
    exact (Finset.mem_filter.mp hx).2 n hn
  · intro a q hra haq hqh Q hQ hhigh hmass
    have ha : 0 ≤ a := hr.trans hra
    have hq : q < T := hqh.trans_lt hh
    have hbudget : (∫ t in Ioc a q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W :=
      (hu.integral_gradientSquared_le_initial_budget hν ha haq.le hq).trans (le_add_of_nonneg_left zero_le_one)
    obtain ⟨second, P, hPQ, _, hPmass, v, hfloor, _⟩ :=
      hu.exists_aboveFloor_parent_of_charged_pairs ha haq hq hd hW Q hhigh hbudget hmass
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
    have hcap := (hu.integral_ownershipInputClusterPower_le_gradient ha hq L 0).trans hbudget
    have hmass' : small ^ 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc a q,
        ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
      simpa only [hhalf] using hPmass
    obtain ⟨t, ht, htlevel⟩ := hu.exists_earlier_ownership_residual_input_power_of_integral
      ha haq hq hsmall hW P L H second
      (fun z hz => Finset.mem_image_of_mem opp hz) (fun z hz => Finset.mem_image_of_mem high hz) hcap hmass'
    obtain ⟨x, hx, hcluster, hglobal⟩ := hparents H hHU hqh ⟨t, ⟨hra.trans_lt ht.1, ht.2⟩, htlevel⟩
    have hxFloor : ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n := by
      simpa only [hcluster] using hfloor
    exact ⟨second, P, hPQ, hPmass, x, Finset.mem_filter.mpr ⟨hx, hxFloor⟩, hcluster, hglobal⟩

end NavierStokes
