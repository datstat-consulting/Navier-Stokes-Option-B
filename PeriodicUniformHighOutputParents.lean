import PeriodicHighLowEnergyBudget
import PeriodicLowPairFrequencyBound
import PeriodicChargedHighOutputParent

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 5000000 in
/-- A charged family feeding outputs at or above eight times the floor
    has a preassigned above-floor parent carrying a fixed fraction of the
    stated charge threshold. -/
theorem SolvesOn.exists_energyBounded_uniform_highOutput_parents
    {T ν r horizon d floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r) (hh : horizon < T)
    (hd : 0 < d) (hfloor : 0 < floor) (U : Finset OwnershipInputPacketIndex) :
    ∃ events : Finset FloorTaylorEvent,
      (∀ x ∈ events, ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ q ∈ Ioc r horizon, ∀ S D : Finset WaveVector,
      (∀ n ∈ D, 8 * floor ≤ frequencyMagnitude n) →
      ∀ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2.1 ∈ U ∧ z.2.2 ∈ U ∧ z.2.MeetsConvectionSupport S D) →
      d ^ 2 ≤ ∑ z ∈ Q, ‖∫ t in Ioc r q,
        ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 →
      ∃ second : Bool, ∃ P ⊆ Q,
        d ^ 2 / 4 ≤ ∑ z ∈ P, ‖∫ t in Ioc r q,
          ⟪ownershipInteractionPacketAtom (r := r) (s := q) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 ∧
        ∃ x ∈ events, x.1 = P.image (fun z => if second then z.2.2 else z.2.1) ∧
          AffineGlobalParent hu r q x := by
  classical
  obtain ⟨events, hfloorEvents, hsplit⟩ := hu.exists_energyBounded_highParent_or_lowPair_charge
    (floor := floor) hν hr hh hd U
  refine ⟨events, hfloorEvents, ?_⟩
  intro q hq S D hD Q hQ hmass
  rcases hsplit q hq Q (fun z hz => ⟨(hQ z hz).1, (hQ z hz).2.1⟩) hmass with hhigh | hlow
  · exact hhigh
  · obtain ⟨P, hPQ, hbelow, hPmass⟩ := hlow
    have hPne : P.Nonempty := by
      by_contra h
      have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [hPempty, Finset.sum_empty] at hPmass
      have hpos : 0 < d ^ 2 / 2 := by positivity
      exact hpos.not_ge hPmass
    obtain ⟨z, hz⟩ := hPne
    obtain ⟨m, hm, n, hn, hsum⟩ := (hQ z (hPQ hz)).2.2
    have hlowOutput := ownershipLowPair_output_lt_eight_floor hfloor z.2.1 z.2.2
      (hbelow z hz).1 (hbelow z hz).2 (Finset.mem_inter.mp hm).1 (Finset.mem_inter.mp hn).1
    exact (hlowOutput.not_ge (hD (m + n) hsum)).elim

end NavierStokes
