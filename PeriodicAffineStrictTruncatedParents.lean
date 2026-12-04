import PeriodicAffineStrictChargedParents
import AnnularRecurrentOwnership

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 7000000 in
/-- A charged above-floor bundle with both inputs meeting a common cutoff
    has a strict first-crossing parent whose whole cluster stays below four
    times that cutoff. The parent retains at least half the squared charge. -/
theorem SolvesOn.exists_uniform_strict_truncated_parents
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
      ∀ q ∈ Ioc r horizon, ∀ (Q : Finset OwnershipInteractionPacketIndex) (M : ℝ),
      (∀ z ∈ Q, z.2.1 ∈ U ∧ z.2.2 ∈ U) →
      (∀ z ∈ Q, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor a) z.2.1 ∨
        ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor a) z.2.2) →
      (∀ z ∈ Q, ∀ second : Bool,
        (ownershipInputPacketModes (if second then z.2.2 else z.2.1) ∩ annularCutoffModes M).Nonempty) →
      d ^ 2 ≤ affineBundleChargeSq hu r q Q →
      ∃ second : Bool, ∃ P ⊆ Q,
        (∀ z ∈ P, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor a)
          (if second then z.2.2 else z.2.1)) ∧
        d ^ 2 / 2 ≤ affineBundleChargeSq hu r q P ∧
        ∃ x ∈ events, x.1 = P.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineStrictParentAtLevel hu r q level x ∧
          ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * M := by
  classical
  obtain ⟨level, hlevel, Λ, hΛ, hparents⟩ := hu.exists_uniform_strict_charged_highParents hr hd hW
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro a ha horizon hh U hbudget
  obtain ⟨events, hevents, hparents⟩ := hparents a ha horizon hh U hbudget
  refine ⟨events, hevents, ?_⟩
  intro q hq Q M hQ hfloor hcut hmass
  obtain ⟨second, P, hPQ, hPfloor, hPmass, x, hx, hxP, hparent⟩ :=
    hparents q hq Q hQ hfloor hmass
  refine ⟨second, P, hPQ, hPfloor, hPmass, x, hx, hxP, hparent, ?_⟩
  intro n hn
  rw [hxP] at hn
  obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
  exact ownershipInputPacket_frequency_le_of_cutoff_overlap (hcut z (hPQ hz) second) hnj

end NavierStokes
