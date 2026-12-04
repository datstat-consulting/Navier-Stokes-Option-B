import PeriodicHighLowEnergyBudget
import PeriodicDynamicAffineHighLowCoverage

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 5000000 in
/-- One preassigned parent list handles every charged bundle whose packets
    each have an above-floor input. -/
theorem SolvesOn.exists_energyBounded_highParent_of_highPairs
    {T ν r horizon d floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r) (hh : horizon < T)
    (hd : 0 < d) (U : Finset OwnershipInputPacketIndex) :
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ q ∈ Ioc r horizon, ∀ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2.1 ∈ U ∧ z.2.2 ∈ U) →
      (∀ z ∈ Q, ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2) →
      d ^ 2 ≤ affineBundleChargeSq hu r q Q →
      ∃ second : Bool, ∃ P ⊆ Q,
        d ^ 2 / 4 ≤ affineBundleChargeSq hu r q P ∧
        ∃ x ∈ events, x.1 = P.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineGlobalParent hu r q x := by
  obtain ⟨events, hevents, hsplit⟩ :=
    hu.exists_energyBounded_highParent_or_lowPair_charge hν hr hh hd U
  refine ⟨events, hevents, ?_⟩
  intro q hq Q hU hhigh hmass
  rcases hsplit q hq Q hU hmass with hparent | ⟨P, hPQ, hbelow, hPmass⟩
  · exact hparent
  · have hPempty : P = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨z, hz⟩
      rcases hhigh z (hPQ hz) with h₀ | h₁
      · exact (hbelow z hz).1 h₀
      · exact (hbelow z hz).2 h₁
    rw [hPempty, Finset.sum_empty] at hPmass
    nlinarith [sq_pos_of_pos hd]

end NavierStokes
