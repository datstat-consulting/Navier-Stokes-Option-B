import HilbertBandSections
import Mathlib.Topology.Bases

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- Every closed subspace of a separable Hilbert space admits finite
    Galerkin sections whose ambient extensions converge strongly to
    the identity and preserve the subspace. -/
theorem exists_hilbertBandSectionProjections
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] (W : Submodule ℝ E) (hW : IsClosed (W : Set E)) :
    ∃ (Q : ℕ → E →L[ℝ] E) (V : ℕ → Submodule ℝ E),
      (∀ n, FiniteDimensional ℝ (V n)) ∧
      (∀ n, V n ≤ W) ∧ (∀ n, ‖Q n‖ ≤ 3) ∧
      (∀ x, Tendsto (fun n => Q n x) atTop (𝓝 x)) ∧
      (∀ n, (Q n).adjoint = Q n) ∧ (∀ n x, Q n (Q n x) = Q n x) ∧
      (∀ n x, x ∈ W → Q n x ∈ V n) := by
  letI : CompleteSpace W := hW.completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq W
  let f (n : ℕ) : E := u n
  have hf (i : ℕ) : f i ∈ W := (u i).property
  have hdense (y : E) (hy : y ∈ W) (ε : ℝ) (hε : 0 < ε) :
      ∃ i, ‖y - f i‖ < ε := by
    obtain ⟨v, hv, hvdist⟩ := (Metric.mem_closure_iff.mp (hu ⟨y, hy⟩)) ε hε
    obtain ⟨i, rfl⟩ := hv
    refine ⟨i, ?_⟩
    simpa only [Subtype.dist_eq, dist_eq_norm, f] using hvdist
  refine ⟨hilbertBandSectionProjection W f, hilbertDenseSection f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    infer_instance
  · exact hilbertDenseSection_le f hf
  · exact hilbertBandSectionProjection_norm_le W f
  · exact tendsto_hilbertBandSectionProjection f hf hdense
  · exact hilbertBandSectionProjection_adjoint W f
  · exact hilbertBandSectionProjection_idempotent f hf
  · exact hilbertBandSectionProjection_band_mem f hf

end NavierStokes
