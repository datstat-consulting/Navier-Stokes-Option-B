import PeriodicDynamicAffineHighLowCoverage
import PeriodicLowPairFrequencyBound
import PeriodicHeatWindowParent

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- If all interactions in the source list feed a sufficiently high
    output, high/low coverage gives an active above-floor parent. -/
theorem AffineHighLowWitness.active_parent_of_high_output
    {T ν origin hit M d bound floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {S D V : Finset WaveVector}
    {J : Finset OwnershipSpatialSourceIndex} {events highEvents active : Finset FloorTaylorEvent}
    (hfloor : 0 < floor) (hd : 0 < d) (hbound : 0 < bound)
    (hD : ∀ n ∈ D, 8 * floor ≤ frequencyMagnitude n)
    (hcontact : ∀ z ∈ J, z.MeetsConvectionSupport V D)
    (h : AffineHighLowWitness (origin := origin) (hit := hit) (M := M) (d := d) (bound := bound)
      (floor := floor) hu S J events highEvents active) :
    ∃ x ∈ highEvents, x ∈ active ∧ AffineGlobalParent hu origin hit x := by
  classical
  obtain ⟨P, _, hP, _, _, hsplit⟩ := h
  rcases hsplit with ⟨second, Q, hQP, _, x, hx, _, hglobal, hactive⟩ | ⟨Q, hQP, hbelow, hQmass⟩
  · exact ⟨x, hx, hactive, hglobal⟩
  · have hQne : Q.Nonempty := by
      by_contra hQ
      have hQempty : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQ
      rw [hQempty] at hQmass
      have hpos : 0 < (d / (2 * bound)) ^ 2 / 2 := by positivity
      have hzero : affineBundleChargeSq hu origin hit ∅ = 0 := by simp [affineBundleChargeSq]
      rw [hzero] at hQmass
      exact hpos.not_ge hQmass
    obtain ⟨z, hz⟩ := hQne
    have hzJ : z.2 ∈ J := (hP z (hQP hz)).1
    obtain ⟨m, hm, n, hn, hsum⟩ := hcontact z.2 hzJ
    have hlow := ownershipLowPair_output_lt_eight_floor hfloor z.2.1 z.2.2
      (hbelow z hz).1 (hbelow z hz).2 (Finset.mem_inter.mp hm).1 (Finset.mem_inter.mp hn).1
    exact (hlow.not_ge (hD (m + n) hsum)).elim

end NavierStokes
