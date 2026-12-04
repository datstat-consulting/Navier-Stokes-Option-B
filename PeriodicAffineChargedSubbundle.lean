import PeriodicAffineChargedActiveParent

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- Positive charge makes the retained high-parent subbundle nonempty. -/
theorem AffineChargedActiveHighParent.exists_nonempty_charged_subbundle
    {T ν origin hit M d bound : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {S : Finset WaveVector} {J : Finset OwnershipSpatialSourceIndex}
    {events highEvents active : Finset FloorTaylorEvent}
    (hd : 0 < d) (hbound : 0 < bound)
    (h : AffineChargedActiveHighParent (origin := origin) (hit := hit) (M := M) (d := d) (bound := bound)
      hu S J events highEvents active) :
    ∃ P : Finset OwnershipInteractionPacketIndex, ∃ second : Bool, ∃ Q ⊆ P, Q.Nonempty ∧
      (d / (2 * bound)) ^ 2 / 4 ≤ affineBundleChargeSq hu origin hit Q ∧
      ∃ x ∈ highEvents, x ∈ active ∧
        x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧ AffineGlobalParent hu origin hit x := by
  obtain ⟨P, _, _, _, _, second, Q, hQP, hmass, x, hx, hactive, hcluster, hparent⟩ := h
  have hQ : Q.Nonempty := by
    by_contra hn
    have hQempty : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hpos : 0 < (d / (2 * bound)) ^ 2 / 4 := by positivity
    rw [hQempty] at hmass
    have hzero : affineBundleChargeSq hu origin hit ∅ = 0 := by simp [affineBundleChargeSq]
    rw [hzero] at hmass
    exact hpos.not_ge hmass
  exact ⟨P, second, Q, hQP, hQ, hmass, x, hx, hactive, hcluster, hparent⟩

end NavierStokes
