import HilbertProjectedDetectorWork
import HilbertInvariantResidualEndpointOrSource

open MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 8000000 in
/-- A charged detector either charges its component outside the invariant
    channel, or its channel component transposes to a unit endpoint packet
    in the channel or to a charged forward-source test. -/
theorem hilbert_residual_complement_or_endpoint_or_source
    {a b δ M η : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (A : ℝ → E →L[ℝ] E) (g y f : ℝ → E)
    (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf : ContinuousOn f (Icc a b))
    (hAinv : ∀ t ∈ Icc a b, ∀ x ∈ W, (A t).adjoint x ∈ W)
    (hAnorm : ∀ t ∈ Icc a b, ‖A t‖ ≤ M) (hgnorm : ∀ t ∈ Icc a b, ‖g t‖ ≤ η)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(A t) (y t) + f t) (Icc a b) t)
    (hcharge : δ ≤ |∫ t in a..b, ⟪y t, g t⟫_ℝ|) :
    let C := 1 + Real.exp ((M + 1) * (b - a)) * (η * Real.sqrt (b - a))
    let gp (t : ℝ) := W.starProjection (g t)
    0 < C ∧
      (δ / 2 ≤ |∫ t in a..b, ⟪y t, g t - gp t⟫_ℝ| ∨
        ∃ z : ℝ → E, z b = 0 ∧
          (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - gp t) (Icc a b) t) ∧
          (∀ t ∈ Icc a b, ‖z t‖ ≤ C) ∧
          (∀ t ∈ Icc a b, z t ∈ W) ∧
          ((∃ φ : E, ‖φ‖ = 1 ∧ φ ∈ W ∧ δ / (4 * C) ≤ |⟪y a, φ⟫_ℝ|) ∨
            δ / 4 ≤ |∫ t in a..b, ⟪f t, z t⟫_ℝ|)) := by
  intro C gp
  have hC : 0 < C := by dsimp only [C]; positivity
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  obtain ⟨hgp, hgpmem, hsplit⟩ := projected_detector_work_split hab W y g hyc hg hcharge
  refine ⟨hC, ?_⟩
  rcases hsplit with hwork | hcomplement
  · right
    have hnorm (t : ℝ) (ht : t ∈ Icc a b) : ‖gp t‖ ≤ η := (hgpmem t).2.trans (hgnorm t ht)
    have hδ' : 0 < δ / 2 := by positivity
    obtain ⟨_, z, hterm, hz, hzbound, hzW, hbranch⟩ :=
      exists_hilbert_invariantResidual_endpoint_packet_or_source hab hδ' hM hη W A gp y f
        hA hgp hf hAinv (fun t _ => (hgpmem t).1) hAnorm hnorm hy hwork
    refine ⟨z, hterm, hz, hzbound, hzW, ?_⟩
    rcases hbranch with ⟨φ, hφ, hφW, hp⟩ | hsource
    · left
      refine ⟨φ, hφ, hφW, ?_⟩
      have heq : (δ / 2) / (2 * C) = δ / (4 * C) := by ring
      rwa [heq] at hp
    · right
      have heq : (δ / 2) / 2 = δ / 4 := by ring
      rwa [heq] at hsource
  · exact Or.inl hcomplement

end NavierStokes
