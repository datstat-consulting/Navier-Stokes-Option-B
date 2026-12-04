import PeriodicDynamicReceiverSaturation

open MeasureTheory Set

namespace NavierStokes

/-- Every above-threshold test for the current receiver has an active
    preassigned parent, or an explicit below-floor frequency. -/
def DynamicAffineParentCoverage {ι : Type*} {T ν origin M duration floor q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space)
    (upper : ι → ℝ) (events active : Finset FloorTaylorEvent) : Prop :=
  ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, physicalTime scale origin t ≤ q →
    upper i < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| →
    ∃ x ∈ events, AffineGlobalParent hu origin (physicalTime scale origin t) x ∧
      (x ∈ active ∨ ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < floor)

/-- A dynamically chosen test can be retested against the same parent
    universe; a failure supplies a fresh earlier admitted event. -/
theorem dynamicAffineParentCoverage_or_fresh
    {ι : Type*} {T ν r origin M duration floor q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hrorigin : r ≤ origin) (scale : ℝˣ) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space) (upper : ι → ℝ)
    (events admitted active : Finset FloorTaylorEvent)
    (hclass : ∀ x ∈ events, x ∈ admitted ∨
      ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < floor)
    (hparents : ∀ i ∈ labels, ∀ t ∈ Icc 0 duration,
      upper i < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| →
      ∃ x ∈ events, AffineGlobalParent hu origin (physicalTime scale origin t) x) :
    DynamicAffineParentCoverage hu (origin := origin) (M := M) (duration := duration) (floor := floor) (q := q)
      scale center frame labels Ψ upper events active ∨
    ∃ x ∈ admitted, x ∉ active ∧ x.2 ∈ Ico r q := by
  classical
  by_cases hdone : DynamicAffineParentCoverage hu (origin := origin) (M := M) (duration := duration)
      (floor := floor) (q := q) scale center frame labels Ψ upper events active
  · exact Or.inl hdone
  · right
    unfold DynamicAffineParentCoverage at hdone
    obtain ⟨i, hi⟩ := not_forall.mp hdone
    obtain ⟨hi, hi'⟩ := Classical.not_imp.mp hi
    obtain ⟨t, ht⟩ := not_forall.mp hi'
    obtain ⟨ht, ht'⟩ := Classical.not_imp.mp ht
    obtain ⟨htime, ht''⟩ := Classical.not_imp.mp ht'
    obtain ⟨hbad, hnot⟩ := Classical.not_imp.mp ht''
    obtain ⟨x, hx, hparent⟩ := hparents i hi t ht hbad
    have hnotCovered : ¬(x ∈ active ∨ ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < floor) := by
      intro h
      exact hnot ⟨x, hx, hparent, h⟩
    have hfresh : x ∉ active := fun h => hnotCovered (Or.inl h)
    have hadmitted : x ∈ admitted := by
      rcases hclass x hx with h | h
      · exact h
      · exact (hnotCovered (Or.inr h)).elim
    have hxq : x.2 ∈ Ico r q := ⟨hrorigin.trans hparent.2.1.1, hparent.2.1.2.trans_le htime⟩
    exact ⟨x, hadmitted, hfresh, hxq⟩

end NavierStokes
