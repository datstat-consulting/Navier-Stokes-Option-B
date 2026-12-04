import PeriodicAffineLowPairShortInterval

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- If the short-interval low-pair bound is below its charge threshold,
    every affine crossing has an active above-floor input parent. -/
theorem AffineHighLowWitness.active_parent_of_small_lowPair
    {T ν origin hit M d bound floor cutoff : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {S : Finset WaveVector} {J : Finset OwnershipSpatialSourceIndex}
    {events highEvents active : Finset FloorTaylorEvent}
    (hν : 0 ≤ ν) (horigin : 0 ≤ origin) (hhit : origin < hit) (hT : hit < T)
    (hfloor : 0 < floor) (hcutoff : 0 ≤ cutoff)
    (hS : S ⊆ annularCutoffModes cutoff)
    (hsmall : ((4 * floor) ^ 2 * cellEnergy 0 u₀) *
      ((4 * cutoff) ^ 2 * cellEnergy 0 u₀) * (hit - origin) < (d / (2 * bound)) ^ 2 / 2)
    (h : AffineHighLowWitness (origin := origin) (hit := hit) (M := M) (d := d) (bound := bound)
      (floor := floor) hu S J events highEvents active) :
    ∃ x ∈ highEvents, x ∈ active ∧ AffineGlobalParent hu origin hit x := by
  obtain ⟨P, _, hP, _, _, hsplit⟩ := h
  rcases hsplit with ⟨second, Q, hQP, _, x, hx, _, hglobal, hactive⟩ | ⟨Q, hQP, hbelow, hQmass⟩
  · exact ⟨x, hx, hactive, hglobal⟩
  · have hsecond (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) :
        (ownershipInputPacketModes z.2.2 ∩ annularCutoffModes cutoff).Nonempty := by
      obtain ⟨n, hn⟩ := (hP z (hQP hz)).2.2
      exact ⟨n, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hn).1, hS (Finset.mem_inter.mp hn).2⟩⟩
    have hcharge := hu.affineBundleChargeSq_le_lowPair_short_interval hν horigin hhit hT hfloor hcutoff Q
      (fun z hz => (hbelow z hz).1) hsecond
    exact ((not_le_of_gt hsmall) (hQmass.trans hcharge)).elim

end NavierStokes
