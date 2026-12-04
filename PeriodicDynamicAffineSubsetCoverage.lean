import PeriodicDynamicAffineSubsetParents
import PeriodicDynamicAffineCoverage

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- A physical parent with the specific packet bundle that caused the
    affine residual crossing. -/
def AffineChargedSubsetParent {T ν origin hit M d bound : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (S : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex) (x : FloorTaylorEvent) : Prop :=
  ∃ P : Finset OwnershipInteractionPacketIndex, P.Nonempty ∧
    (∀ z ∈ P, z.2 ∈ J ∧ (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
      (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
    (d / (2 * bound)) ^ 2 ≤
      (∑ z ∈ P, ‖∫ q in Ioc origin hit,
        ⟪ownershipInteractionPacketAtom (r := origin) (s := hit) z q,
          normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2) ∧
    x.1 = recurrentOwnershipInputs P ∧ AffineGlobalParent hu origin hit x

/-- Every active receiver crossing is covered by its charged parent or
    has an input of that actual charged bundle below the recurrent floor. -/
def DynamicAffineSubsetCoverage {ι : Type*} {T ν origin M duration floor q d bound : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (S : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space)
    (events active : Finset FloorTaylorEvent) : Prop :=
  ∀ i ∈ labels, ∀ t ∈ Icc 0 duration, physicalTime scale origin t ≤ q →
    2 * d < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| →
    ∃ x ∈ events, AffineChargedSubsetParent (origin := origin) (hit := physicalTime scale origin t)
      (M := M) (d := d) (bound := bound) hu S J x ∧
      (x ∈ active ∨ ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < floor)

/-- Failure of exact-bundle coverage produces a fresh earlier admitted
    parent; the packet witness is retained when coverage holds. -/
theorem dynamicAffineSubsetCoverage_or_fresh
    {ι : Type*} {T ν r origin M duration floor q d bound : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hrorigin : r ≤ origin) (scale : ℝˣ) (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space)
    (S : Finset WaveVector) (J : Finset OwnershipSpatialSourceIndex)
    (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space)
    (events admitted active : Finset FloorTaylorEvent)
    (hclass : ∀ x ∈ events, x ∈ admitted ∨
      ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < floor)
    (hparents : ∀ i ∈ labels, ∀ t ∈ Icc 0 duration,
      2 * d < |∫ z in (0 : ℝ)..t, parabolicAffineMovingLowSourceTrace scale origin M u center frame (Ψ active i) z| →
      ∃ x ∈ events, AffineChargedSubsetParent (origin := origin) (hit := physicalTime scale origin t)
        (M := M) (d := d) (bound := bound) hu S J x) :
    DynamicAffineSubsetCoverage (origin := origin) (M := M) (duration := duration) (floor := floor)
      (q := q) (d := d) (bound := bound) hu scale center frame S J labels Ψ events active ∨
    ∃ x ∈ admitted, x ∉ active ∧ x.2 ∈ Ico r q := by
  classical
  by_cases hdone : DynamicAffineSubsetCoverage (origin := origin) (M := M) (duration := duration) (floor := floor)
      (q := q) (d := d) (bound := bound) hu scale center frame S J labels Ψ events active
  · exact Or.inl hdone
  · right
    unfold DynamicAffineSubsetCoverage at hdone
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
    obtain ⟨_, _, _, _, _, hglobal⟩ := hparent
    have hxq : x.2 ∈ Ico r q := ⟨hrorigin.trans hglobal.2.1.1, hglobal.2.1.2.trans_le htime⟩
    exact ⟨x, hadmitted, hfresh, hxq⟩

end NavierStokes
