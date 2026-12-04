import PeriodicDynamicAffineParentScale

open MeasureTheory Set
open scoped Classical

namespace NavierStokes

/-- Every strict affine witness either has a first-input velocity test at
    the original low-input cutoff, or retains a charged subbundle whose
    selected parent comes from the second input. -/
theorem DynamicAffineStrictHighWitness.firstInput_velocityTest_or_secondInput
    {ι : Type*} {T ν origin M duration floor q d bound level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {scale : ℝˣ} {center : ℝ → Space} {frame : ℝ → Space ≃L[ℝ] Space}
    {S : Finset WaveVector} {J : Finset OwnershipSpatialSourceIndex}
    {labels : Finset ι} {Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space}
    {events active : Finset FloorTaylorEvent} {x : FloorTaylorEvent}
    (h : DynamicAffineStrictHighWitness (origin := origin) (M := M) (duration := duration)
      (floor := floor) (q := q) (d := d) (bound := bound) (level := level)
      hu scale center frame S J labels Ψ events active x)
    (horigin : 0 ≤ origin) (hqT : q < T) :
    HeatInputVelocityParent u origin x.2 (max 1 M) level x.1 ∨
      ∃ t ∈ Icc 0 duration, ∃ Q : Finset OwnershipInteractionPacketIndex,
        ((d / 2) / (2 * bound)) ^ 2 / 2 ≤ affineBundleChargeSq hu origin (physicalTime scale origin t) Q ∧
        x.1 = Q.image (fun z => z.2.2) ∧
        ∀ z ∈ Q, (ownershipInputPacketModes z.2.2 ∩ S).Nonempty := by
  rcases h.firstInput_bounded_or_secondInput with hband | hsecond
  · left
    obtain ⟨i, hi, t, ht, htq, hcross, P, hP, hPmass, second, Q, hQP, hQmass, hx, hxQ, hparent⟩ := h
    exact hparent.heatInputVelocityParent_of_frequency_bound horigin (htq.trans_lt hqT) hband
  · exact Or.inr hsecond

end NavierStokes
