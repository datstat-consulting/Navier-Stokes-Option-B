import PeriodicUniformAboveFloorParents

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 5000000 in
/-- Every charged bundle either yields an above-floor parent from a
    high-contact subbundle, or retains half the charge threshold on
    interactions for which neither input packet lies wholly above the floor. -/
theorem SolvesOn.exists_uniform_highParent_or_lowPair_charge
    {T ν r horizon d W floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hh : horizon < T)
    (hd : 0 < d) (hW : 0 < W) (U : Finset OwnershipInputPacketIndex)
    (hbudget : ∀ q ∈ Ioc r horizon,
      (∫ t in Ioc r q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W) :
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ q ∈ Ioc r horizon, ∀ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2.1 ∈ U ∧ z.2.2 ∈ U) →
      d ^ 2 ≤ ∑ z ∈ Q, ‖∫ t in Ioc r q,
        ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 →
      (∃ second : Bool, ∃ P ⊆ Q,
        d ^ 2 / 4 ≤ ∑ z ∈ P, ‖∫ t in Ioc r q,
          ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
        ∃ x ∈ events, x.1 = P.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineGlobalParent hu r q x) ∨
      (∃ P ⊆ Q,
        (∀ z ∈ P, ¬ ownershipInputPacketAboveFloor floor z.2.1 ∧
          ¬ ownershipInputPacketAboveFloor floor z.2.2) ∧
        d ^ 2 / 2 ≤ ∑ z ∈ P, ‖∫ t in Ioc r q,
          ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) := by
  classical
  let small := d / Real.sqrt 2
  have hsmall : 0 < small := by dsimp only [small]; positivity
  have hhalf : small ^ 2 = d ^ 2 / 2 := by
    dsimp only [small]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨parents, hparents⟩ := hu.exists_uniform_aboveFloor_charged_parents
    (floor := floor) hr hh hsmall hW U hbudget
  let events := parents.filter fun x => ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n
  refine ⟨events, ?_, ?_⟩
  · intro x hx n hn
    exact (Finset.mem_filter.mp hx).2 n hn
  · intro q hq Q hQ hmass
    let mass (z : OwnershipInteractionPacketIndex) := ‖∫ t in Ioc r q,
      ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2
    let high := Q.filter fun z => ownershipInputPacketAboveFloor floor z.2.1 ∨
      ownershipInputPacketAboveFloor floor z.2.2
    let low := Q \ high
    change d ^ 2 ≤ ∑ z ∈ Q, mass z at hmass
    by_cases hhigh : small ^ 2 ≤ ∑ z ∈ high, mass z
    · left
      have hhighQ : high ⊆ Q := Finset.filter_subset _ _
      obtain ⟨second, P, hP, _, hPmass, x, hx, hcluster, hfloor, hglobal⟩ :=
        hparents q hq high (fun z hz => hQ z (hhighQ hz)) (fun z hz => (Finset.mem_filter.mp hz).2) hhigh
      refine ⟨second, P, hP.trans hhighQ, ?_, x, Finset.mem_filter.mpr ⟨hx, hfloor⟩, hcluster, hglobal⟩
      change d ^ 2 / 4 ≤ ∑ z ∈ P, mass z
      rw [hhalf] at hPmass
      linarith only [hPmass]
    · right
      have hsplit : (∑ z ∈ low, mass z) + ∑ z ∈ high, mass z = ∑ z ∈ Q, mass z :=
        Finset.sum_sdiff (Finset.filter_subset _ _)
      refine ⟨low, Finset.sdiff_subset, ?_, ?_⟩
      · intro z hz
        obtain ⟨hzQ, hzHigh⟩ := Finset.mem_sdiff.mp hz
        have hn : ¬(ownershipInputPacketAboveFloor floor z.2.1 ∨
            ownershipInputPacketAboveFloor floor z.2.2) := fun h => hzHigh (Finset.mem_filter.mpr ⟨hzQ, h⟩)
        exact not_or.mp hn
      · change d ^ 2 / 2 ≤ ∑ z ∈ low, mass z
        linarith only [hhalf, hsplit, hmass, lt_of_not_ge hhigh]

end NavierStokes
