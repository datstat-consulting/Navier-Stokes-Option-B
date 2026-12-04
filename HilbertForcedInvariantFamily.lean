import HilbertForcedAdjointSubspace
import HilbertBoundedAdjointStability

open MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 6000000 in
/-- A uniformly bounded family of forcing tests admits forced adjoints
    at arbitrary terminal times in one invariant channel, with one norm cap. -/
theorem exists_forced_invariant_adjoint_family
    {ι : Type*} {a b M η : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hAinv : ∀ t ∈ Icc a b, ∀ x ∈ W, (A t).adjoint x ∈ W)
    (hAnorm : ∀ t ∈ Icc a b, ‖A t‖ ≤ M)
    (τ : ι → ℝ) (hτ : ∀ i, τ i ∈ Icc a b)
    (g : ι → ℝ → E) (hg : ∀ i, ContinuousOn (g i) (Icc a b))
    (hgW : ∀ i t, t ∈ Icc a b → g i t ∈ W)
    (hgnorm : ∀ i t, t ∈ Icc a b → ‖g i t‖ ≤ η) :
    let C := 1 + Real.exp ((M + 1) * (b - a)) * (η * Real.sqrt (b - a))
    0 < C ∧ ∃ z : ι → ℝ → E,
      (∀ i, z i (τ i) = 0) ∧
      (∀ i t, t ∈ Icc a (τ i) → HasDerivWithinAt (z i)
        ((A t).adjoint (z i t) - g i t) (Icc a (τ i)) t) ∧
      (∀ i t, t ∈ Icc a (τ i) → z i t ∈ W) ∧
      ∀ i t, t ∈ Icc a (τ i) → ‖z i t‖ ≤ C := by
  classical
  intro C
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨hC, ?_⟩
  have hfamily : ∀ i, ∃ z : ℝ → E, z (τ i) = 0 ∧
      (∀ t ∈ Icc a (τ i), HasDerivWithinAt z ((A t).adjoint (z t) - g i t) (Icc a (τ i)) t) ∧
      (∀ t ∈ Icc a (τ i), z t ∈ W) ∧
      ∀ t ∈ Icc a (τ i), ‖z t‖ ≤ C := by
    intro i
    have hsub : Icc a (τ i) ⊆ Icc a b := Icc_subset_Icc_right (hτ i).2
    obtain ⟨z, hterm, hz, hzW⟩ := exists_backward_forced_invariant_hilbert_adjoint (hτ i).1
      W A (g i) (hA.mono hsub) ((hg i).mono hsub)
      (fun t ht x hx => hAinv t (hsub ht) x hx) (fun t ht => hgW i t (hsub ht))
    have hexp : Real.exp ((M + 1) * (τ i - a)) ≤ Real.exp ((M + 1) * (b - a)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hτ i).2 a) (by linarith)
    have hsqrt : Real.sqrt (τ i - a) ≤ Real.sqrt (b - a) :=
      Real.sqrt_le_sqrt (sub_le_sub_right (hτ i).2 a)
    have hproduct : η * Real.sqrt (τ i - a) ≤ η * Real.sqrt (b - a) :=
      mul_le_mul_of_nonneg_left hsqrt hη
    have hcap (t : ℝ) (ht : t ∈ Icc a (τ i)) : ‖z t‖ ≤ C := by
      have he := hilbert_bounded_forced_adjoint_estimate (hτ i).1 hM hη A (g i) z
        (hA.mono hsub) ((hg i).mono hsub) (fun q hq => hAnorm q (hsub hq))
        (fun q hq => hgnorm i q (hsub hq)) hz t ht
      rw [hterm, norm_zero, zero_add] at he
      have hcmp : Real.exp ((M + 1) * (τ i - a)) * (η * Real.sqrt (τ i - a)) ≤
          Real.exp ((M + 1) * (b - a)) * (η * Real.sqrt (b - a)) :=
        mul_le_mul hexp hproduct (by positivity) (Real.exp_pos _).le
      dsimp only [C]
      linarith only [he, hcmp]
    exact ⟨z, hterm, hz, hzW, hcap⟩
  choose z hz using hfamily
  exact ⟨z, fun i => (hz i).1, fun i => (hz i).2.1,
    fun i => (hz i).2.2.1, fun i => (hz i).2.2.2⟩

end NavierStokes
