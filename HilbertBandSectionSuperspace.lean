import HilbertBandSectionExistence

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The ambient extension changes a vector only by an element of the
    band used to construct its finite section. -/
theorem sub_hilbertBandSectionProjection_mem {W : Submodule ℝ E} [W.HasOrthogonalProjection]
    (f : ℕ → E) (hf : ∀ i, f i ∈ W) (n : ℕ) (x : E) :
    x - hilbertBandSectionProjection W f n x ∈ W := by
  have hP : hilbertDenseSectionProjection f n x ∈ W :=
    hilbertDenseSection_le f hf n ((hilbertDenseSection f n).starProjection_apply_mem x)
  have hW : W.starProjection x ∈ W := W.starProjection_apply_mem x
  change x - (hilbertDenseSectionProjection f n x + (x - W.starProjection x)) ∈ W
  have heq : x - (hilbertDenseSectionProjection f n x + (x - W.starProjection x)) =
      W.starProjection x - hilbertDenseSectionProjection f n x := by abel
  rw [heq]
  exact W.sub_mem hW hP

/-- A map whose displacement lies in a subspace preserves every
    larger subspace. -/
theorem maps_submodule_of_sub_mem {W U : Submodule ℝ E} (hWU : W ≤ U)
    (Q : E →L[ℝ] E) (hQ : ∀ x, x - Q x ∈ W) {x : E} (hx : x ∈ U) :
    Q x ∈ U := by
  have h := U.sub_mem hx (hWU (hQ x))
  simpa only [sub_sub_cancel] using h

set_option maxHeartbeats 3000000 in
/-- Finite band sections can be extended to strongly convergent ambient
    projections that preserve every subspace containing the band. -/
theorem exists_hilbertBandSections_preserving_superspaces
    [SecondCountableTopology E] (W : Submodule ℝ E) (hW : IsClosed (W : Set E)) :
    ∃ (Q : ℕ → E →L[ℝ] E) (V : ℕ → Submodule ℝ E),
      (∀ n, FiniteDimensional ℝ (V n)) ∧
      (∀ n, V n ≤ W) ∧ (∀ n, ‖Q n‖ ≤ 3) ∧
      (∀ x, Tendsto (fun n => Q n x) atTop (𝓝 x)) ∧
      (∀ n, (Q n).adjoint = Q n) ∧ (∀ n x, Q n (Q n x) = Q n x) ∧
      (∀ n x, x ∈ W → Q n x ∈ V n) ∧
      (∀ n x, x - Q n x ∈ W) := by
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
  refine ⟨hilbertBandSectionProjection W f, hilbertDenseSection f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    infer_instance
  · exact hilbertDenseSection_le f hf
  · exact hilbertBandSectionProjection_norm_le W f
  · exact tendsto_hilbertBandSectionProjection f hf hdense
  · exact hilbertBandSectionProjection_adjoint W f
  · exact hilbertBandSectionProjection_idempotent f hf
  · exact hilbertBandSectionProjection_band_mem f hf
  · exact sub_hilbertBandSectionProjection_mem f hf

end NavierStokes
