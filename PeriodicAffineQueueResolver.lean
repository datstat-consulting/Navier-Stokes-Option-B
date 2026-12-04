import PeriodicAffineCrossingHull

open MeasureTheory Set

namespace NavierStokes

/-- A failed affine test is covered by an active physical parent or by a
    parent with an explicitly identified below-floor frequency. -/
def AffineParentCoverage {ι : Type*} {T ν r origin M duration floor q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (S : Finset WaveVector) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (labels : Finset ι) (Ψ : ι → Space → Space) (upper : ι → ℝ) (δ : ℝ)
    (records : Finset (ι × ℝ)) (events active : Finset FloorTaylorEvent) : Prop :=
  ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, physicalTime scale origin t ≤ q →
    upper i < |∫ z in (0 : ℝ)..t, parabolicAffineLowSourceTrace scale origin M u center frame (Ψ i) z| →
    ∃ v ∈ Ioo 0 t, ∃ x ∈ events, (i, v) ∈ records ∧
      AffineRecordedParent hu r origin (physicalTime scale origin v) M (upper i - δ) S x ∧
      (x ∈ active ∨ ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < floor)

/-- An uncovered affine failure supplies a fresh admitted event strictly
    before the current physical hit. -/
theorem affineParentCoverage_or_fresh
    {ι : Type*} {T ν r origin M duration floor q δ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (S : Finset WaveVector) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (labels : Finset ι) (Ψ : ι → Space → Space) (lower upper : ι → ℝ)
    (hlower : ∀ i ∈ labels, 0 ≤ lower i)
    (records : Finset (ι × ℝ)) (events admitted active : Finset FloorTaylorEvent)
    (hclass : ∀ x ∈ events, x ∈ admitted ∨
      ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < floor)
    (hcross : ∀ i ∈ labels, ∀ start t : ℝ, start ∈ Icc 0 t → t ≤ duration →
      |∫ v in (0 : ℝ)..start, parabolicAffineLowSourceTrace scale origin M u center frame (Ψ i) v| ≤ lower i →
      upper i < |∫ v in (0 : ℝ)..t, parabolicAffineLowSourceTrace scale origin M u center frame (Ψ i) v| →
      ∃ v ∈ Ioo start t, ∃ x ∈ events, (i, v) ∈ records ∧
        upper i - 2 * δ ≤ |∫ z in (0 : ℝ)..v, parabolicAffineLowSourceTrace scale origin M u center frame (Ψ i) z| ∧
        physicalTime scale origin start < physicalTime scale origin v ∧
        physicalTime scale origin v < physicalTime scale origin t ∧
        AffineRecordedParent hu r origin (physicalTime scale origin v) M (upper i - δ) S x) :
    AffineParentCoverage hu (r := r) (origin := origin) (M := M) (duration := duration) (floor := floor) (q := q)
      scale S center frame labels Ψ upper δ records events active ∨
    ∃ i ∈ labels, ∃ t ∈ Icc 0 duration, physicalTime scale origin t ≤ q ∧
      upper i < |∫ z in (0 : ℝ)..t, parabolicAffineLowSourceTrace scale origin M u center frame (Ψ i) z| ∧
      ∃ v ∈ Ioo 0 t, ∃ x ∈ events, (i, v) ∈ records ∧
        AffineRecordedParent hu r origin (physicalTime scale origin v) M (upper i - δ) S x ∧
        x ∈ admitted ∧ x ∉ active ∧ x.2 ∈ Ico r q := by
  classical
  by_cases hdone : AffineParentCoverage hu (r := r) (origin := origin) (M := M) (duration := duration)
      (floor := floor) (q := q) scale S center frame labels Ψ upper δ records events active
  · exact Or.inl hdone
  · right
    unfold AffineParentCoverage at hdone
    obtain ⟨i, hi⟩ := not_forall.mp hdone
    obtain ⟨hi, hi'⟩ := Classical.not_imp.mp hi
    obtain ⟨t, ht⟩ := not_forall.mp hi'
    obtain ⟨ht, ht'⟩ := Classical.not_imp.mp ht
    obtain ⟨htime, ht''⟩ := Classical.not_imp.mp ht'
    obtain ⟨hbad, hnot⟩ := Classical.not_imp.mp ht''
    have hreset : |∫ z in (0 : ℝ)..(0 : ℝ), parabolicAffineLowSourceTrace scale origin M u center frame (Ψ i) z| ≤ lower i := by
      simpa using hlower i hi
    obtain ⟨v, hv, x, hx, hrecord, _, _, hvtime, hparent⟩ :=
      hcross i hi 0 t ⟨le_rfl, ht.1⟩ ht.2 hreset hbad
    have hnotCovered : ¬(x ∈ active ∨ ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < floor) := by
      intro h
      exact hnot ⟨v, hv, x, hx, hrecord, hparent, h⟩
    have hfresh : x ∉ active := fun h => hnotCovered (Or.inl h)
    have hadmitted : x ∈ admitted := by
      rcases hclass x hx with h | h
      · exact h
      · exact (hnotCovered (Or.inr h)).elim
    have hxq : x.2 ∈ Ico r q := ⟨hparent.1.2.1.1, (hparent.1.2.1.2.trans hvtime).trans_le htime⟩
    exact ⟨i, hi, t, ht, htime, hbad, v, hv, x, hx, hrecord, hparent, hadmitted, hfresh, hxq⟩

end NavierStokes
