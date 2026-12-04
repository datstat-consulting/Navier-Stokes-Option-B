import HilbertForcedAdjointSubspace
import HilbertForcedAdjointInvariant
import HilbertFixedChargedNormingPacket
import HilbertForcedAdjointExistence
import HilbertBoundedAdjointStability
import HilbertChargedNormingPacket

open MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 8000000 in
/-- A charged continuous Hilbert-space detector transposes to either a
    unit packet in the projected channel at the reset endpoint or a charged forward-source test.
    The forced adjoint and its bound are constructed on the same interval. -/
theorem exists_hilbert_invariantResidual_endpoint_packet_or_source
    {a b δ M η : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (A : ℝ → E →L[ℝ] E) (g y f : ℝ → E)
    (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf : ContinuousOn f (Icc a b))
    (hAinv : ∀ t ∈ Icc a b, ∀ x ∈ W, (A t).adjoint x ∈ W)
    (hgW : ∀ t ∈ Icc a b, g t ∈ W)
    (hAnorm : ∀ t ∈ Icc a b, ‖A t‖ ≤ M)
    (hgnorm : ∀ t ∈ Icc a b, ‖g t‖ ≤ η)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(A t) (y t) + f t) (Icc a b) t)
    (hcharge : δ ≤ |∫ t in a..b, ⟪y t, g t⟫_ℝ|) :
    let C := 1 + Real.exp ((M + 1) * (b - a)) * (η * Real.sqrt (b - a))
    0 < C ∧ ∃ z : ℝ → E,
      z b = 0 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ‖z t‖ ≤ C) ∧
      (∀ t ∈ Icc a b, z t ∈ W) ∧
      ((∃ φ : E, ‖φ‖ = 1 ∧ φ ∈ W ∧ δ / (2 * C) ≤ |⟪y a, φ⟫_ℝ|) ∨
        δ / 2 ≤ |∫ t in a..b, ⟪f t, z t⟫_ℝ|) := by
  intro C
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨hC, ?_⟩
  obtain ⟨z, hterm, hz, hzfixed⟩ :=
    exists_backward_forced_invariant_hilbert_adjoint hab W A g hA hg hAinv hgW
  have hzcont : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hycont : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hzi (t : ℝ) (ht : t ∈ Icc a b) : ‖z t‖ ≤ C := by
    have h := hilbert_bounded_forced_adjoint_estimate hab hM hη A g z hA hg hAnorm hgnorm hz t ht
    rw [hterm, norm_zero, zero_add] at h
    dsimp only [C]
    linarith
  have hfint : IntervalIntegrable (fun t => ⟪f t, z t⟫_ℝ) volume a b :=
    (hf.inner hzcont).intervalIntegrable_of_Icc hab
  have hgint : IntervalIntegrable (fun t => ⟪y t, g t⟫_ℝ) volume a b :=
    (hycont.inner hg).intervalIntegrable_of_Icc hab
  have hbranch := annular_inhomogeneous_adjoint_endpoint_or_source hab hδ A hy hz hterm hfint hgint hcharge
  refine ⟨z, hterm, hz, hzi, hzfixed, ?_⟩
  rcases hbranch with hend | hsource
  · left
    obtain ⟨φ, hφ, hφfixed, hp⟩ := exists_fixed_unit_packet_of_charged_pairing
      (show 0 < δ / 2 by positivity) hC W.starProjection (y a) (z a)
      ((Submodule.starProjection_eq_self_iff).2 (hzfixed a ⟨le_rfl, hab⟩))
      (hzi a ⟨le_rfl, hab⟩) hend
    refine ⟨φ, hφ, (Submodule.starProjection_eq_self_iff).1 hφfixed, ?_⟩
    simpa only [div_div] using hp
  · exact Or.inr hsource

end NavierStokes
