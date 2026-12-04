import PeriodicAffineUniformLowPair

open MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- A charged packet bundle either retains half its mass on pairs with an
    above-floor input or pays the quantitative two-low interval bound. -/
theorem SolvesOn.registeredPacketBundle_high_or_twoLow
    {T ν start finish floor d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hstart : 0 ≤ start) (hinterval : start < finish) (hfinish : finish < T) (hfloor : 0 < floor)
    (P : Finset OwnershipInteractionPacketIndex) (hmass : d ^ 2 ≤ affineBundleChargeSq hu start finish P) :
    (∃ Q ⊆ P,
      (∀ j ∈ Q, ownershipInputPacketAboveFloor floor j.2.1 ∨ ownershipInputPacketAboveFloor floor j.2.2) ∧
      d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish Q) ∨
    d ^ 2 / 2 ≤ ((4 * floor) ^ 2 * cellEnergy 0 u₀) ^ 2 * (finish - start) := by
  classical
  let high (j : OwnershipInteractionPacketIndex) :=
    ownershipInputPacketAboveFloor floor j.2.1 ∨ ownershipInputPacketAboveFloor floor j.2.2
  let Q := P.filter high
  let L := P.filter (fun j => ¬ high j)
  have hsplit : affineBundleChargeSq hu start finish Q + affineBundleChargeSq hu start finish L =
      affineBundleChargeSq hu start finish P := by
    exact Finset.sum_filter_add_sum_filter_not P high _
  by_cases hlow : d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish L
  · right
    have hbelow (j : OwnershipInteractionPacketIndex) (hj : j ∈ L) :
        ¬ ownershipInputPacketAboveFloor floor j.2.1 ∧ ¬ ownershipInputPacketAboveFloor floor j.2.2 :=
      not_or.mp (Finset.mem_filter.mp hj).2
    exact hlow.trans (hu.affineBundleChargeSq_le_twoLow_short_interval hν hstart hinterval hfinish hfloor L hbelow)
  · left
    refine ⟨Q, Finset.filter_subset _ _, fun j hj => (Finset.mem_filter.mp hj).2, ?_⟩
    linarith only [hmass, hsplit, hlow]

end NavierStokes
