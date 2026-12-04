import HilbertForcedInvariantFamily

open MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projecting a uniformly bounded detector family into an invariant
    channel supplies forced adjoints with one cap for all terminal times. -/
theorem exists_projectedDetector_forcedAdjoint_family
    {ι : Type*} {a b M η : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hAinv : ∀ t ∈ Icc a b, ∀ x ∈ W, (A t).adjoint x ∈ W)
    (hAnorm : ∀ t ∈ Icc a b, ‖A t‖ ≤ M)
    (τ : ι → ℝ) (hτ : ∀ i, τ i ∈ Icc a b)
    (g : ι → ℝ → E) (hg : ∀ i, ContinuousOn (g i) (Icc a b))
    (hgnorm : ∀ i t, t ∈ Icc a b → ‖g i t‖ ≤ η) :
    let gp (i : ι) (t : ℝ) := W.starProjection (g i t)
    let C := 1 + Real.exp ((M + 1) * (b - a)) * (η * Real.sqrt (b - a))
    0 < C ∧ ∃ z : ι → ℝ → E,
      (∀ i, z i (τ i) = 0) ∧
      (∀ i t, t ∈ Icc a (τ i) → HasDerivWithinAt (z i)
        ((A t).adjoint (z i t) - gp i t) (Icc a (τ i)) t) ∧
      (∀ i t, t ∈ Icc a (τ i) → z i t ∈ W) ∧
      ∀ i t, t ∈ Icc a (τ i) → ‖z i t‖ ≤ C := by
  intro gp C
  have hgpc : ∀ i, ContinuousOn (gp i) (Icc a b) :=
    fun i => W.starProjection.continuous.comp_continuousOn (hg i)
  have hgpW : ∀ i t, t ∈ Icc a b → gp i t ∈ W :=
    fun i t _ => W.starProjection_apply_mem (g i t)
  have hgpbound : ∀ i t, t ∈ Icc a b → ‖gp i t‖ ≤ η :=
    fun i t ht => (W.norm_starProjection_apply_le (g i t)).trans (hgnorm i t ht)
  exact exists_forced_invariant_adjoint_family hab hM hη W A hA hAinv hAnorm τ hτ gp hgpc hgpW hgpbound

end NavierStokes
