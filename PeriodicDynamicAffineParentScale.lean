import PeriodicDynamicAffineStrictWitnessedStage
import AnnularRecurrentOwnership
import PeriodicAffineStrictParentCutoff

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- A recorded affine parent either lies within four times the original
    low-input cutoff, or is selected from the second input of a charged
    subbundle. The latter retains the original finite Fourier contacts. -/
theorem DynamicAffineStrictHighWitness.firstInput_bounded_or_secondInput
    {ι : Type*} {T ν origin M duration floor q d bound level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {scale : ℝˣ} {center : ℝ → Space} {frame : ℝ → Space ≃L[ℝ] Space}
    {S : Finset WaveVector} {J : Finset OwnershipSpatialSourceIndex}
    {labels : Finset ι} {Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space}
    {events active : Finset FloorTaylorEvent} {x : FloorTaylorEvent}
    (h : DynamicAffineStrictHighWitness (origin := origin) (M := M) (duration := duration)
      (floor := floor) (q := q) (d := d) (bound := bound) (level := level)
      hu scale center frame S J labels Ψ events active x) :
    (∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * M) ∨
      ∃ t ∈ Icc 0 duration, ∃ Q : Finset OwnershipInteractionPacketIndex,
        ((d / 2) / (2 * bound)) ^ 2 / 2 ≤ affineBundleChargeSq hu origin (physicalTime scale origin t) Q ∧
        x.1 = Q.image (fun z => z.2.2) ∧
        ∀ z ∈ Q, (ownershipInputPacketModes z.2.2 ∩ S).Nonempty := by
  obtain ⟨i, hi, t, ht, htq, hcross, P, hP, hPmass, second, Q, hQP, hQmass, hx, hxQ, hparent⟩ := h
  cases second
  · left
    intro n hn
    simp only [Bool.false_eq_true, if_false] at hxQ
    rw [hxQ] at hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    exact ownershipInputPacket_frequency_le_of_cutoff_overlap (hP z (hQP hz)).2.1 hnj
  · right
    refine ⟨t, ht, Q, hQmass, ?_, ?_⟩
    · simpa using hxQ
    · intro z hz
      exact (hP z (hQP hz)).2.2.1

/-- If the Fourier section used by a dynamic source crossing is contained
    in a common cutoff, the selected strict parent is contained in four
    times that cutoff, regardless of which input side was selected. -/
theorem DynamicAffineStrictHighWitness.parent_frequency_le_of_truncation
    {ι : Type*} {T ν origin M duration floor q d bound level R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {scale : ℝˣ} {center : ℝ → Space} {frame : ℝ → Space ≃L[ℝ] Space}
    {S : Finset WaveVector} {J : Finset OwnershipSpatialSourceIndex}
    {labels : Finset ι} {Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space}
    {events active : Finset FloorTaylorEvent} {x : FloorTaylorEvent}
    (h : DynamicAffineStrictHighWitness (origin := origin) (M := M) (duration := duration)
      (floor := floor) (q := q) (d := d) (bound := bound) (level := level)
      hu scale center frame S J labels Ψ events active x)
    (hMR : M ≤ R) (hS : S ⊆ annularCutoffModes R) :
    ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * R := by
  obtain ⟨i, hi, t, ht, htq, hcross, P, hP, hPmass, second, Q, hQP, hQmass, hx, hxQ, hparent⟩ := h
  intro n hn
  rw [hxQ] at hn
  obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
  have hleft : (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes R).Nonempty := by
    obtain ⟨m, hm⟩ := (hP z (hQP hz)).2.1
    obtain ⟨hmPacket, hmCut⟩ := Finset.mem_inter.mp hm
    obtain ⟨hmZero, hmBound⟩ := mem_annularCutoffModes.mp hmCut
    exact ⟨m, Finset.mem_inter.mpr ⟨hmPacket, mem_annularCutoffModes.mpr ⟨hmZero, hmBound.trans hMR⟩⟩⟩
  have hright : (ownershipInputPacketModes z.2.2 ∩ annularCutoffModes R).Nonempty := by
    obtain ⟨m, hm⟩ := (hP z (hQP hz)).2.2.1
    exact ⟨m, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm).1, hS (Finset.mem_inter.mp hm).2⟩⟩
  have hselected : (ownershipInputPacketModes (if second then z.2.2 else z.2.1) ∩
      annularCutoffModes R).Nonempty := by
    cases second
    · simpa using hleft
    · simpa using hright
  exact ownershipInputPacket_frequency_le_of_cutoff_overlap hselected hnj

/-- A truncated dynamic witness supplies a first-crossing velocity test
    at the explicit cutoff, with no cluster-cardinality factor. -/
theorem DynamicAffineStrictHighWitness.parent_velocityTest_of_truncation
    {ι : Type*} {T ν origin M duration floor q d bound level R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {scale : ℝˣ} {center : ℝ → Space} {frame : ℝ → Space ≃L[ℝ] Space}
    {S : Finset WaveVector} {J : Finset OwnershipSpatialSourceIndex}
    {labels : Finset ι} {Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space}
    {events active : Finset FloorTaylorEvent} {x : FloorTaylorEvent}
    (h : DynamicAffineStrictHighWitness (origin := origin) (M := M) (duration := duration)
      (floor := floor) (q := q) (d := d) (bound := bound) (level := level)
      hu scale center frame S J labels Ψ events active x)
    (horigin : 0 ≤ origin) (hqT : q < T) (hMR : M ≤ R) (hS : S ⊆ annularCutoffModes R) :
    HeatInputVelocityParent u origin x.2 (max 1 R) level x.1 := by
  have hband := h.parent_frequency_le_of_truncation hMR hS
  obtain ⟨i, hi, t, ht, htq, hcross, P, hP, hPmass, second, Q, hQP, hQmass, hx, hxQ, hparent⟩ := h
  exact hparent.heatInputVelocityParent_of_frequency_bound horigin (htq.trans_lt hqT) hband

end NavierStokes
