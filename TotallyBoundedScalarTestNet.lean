import CompactScalarTestNet

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- A totally bounded family of continuous scalar tests has a finite
    uniform approximation using tests from the family itself. -/
theorem exists_totallyBounded_scalarTest_uniform_net
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (K : Set C(X, ℝ)) (hK : TotallyBounded K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ tests : Finset C(X, ℝ), (∀ g ∈ tests, g ∈ K) ∧
      ∀ f ∈ K, ∃ g ∈ tests, ∀ x : X, |f x - g x| < δ := by
  classical
  obtain ⟨S, hS, hSfinite, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded hK δ hδ
  refine ⟨hSfinite.toFinset, ?_, ?_⟩
  · intro g hg
    exact hS (hSfinite.mem_toFinset.mp hg)
  · intro f hf
    obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.mp (hcover hf)
    have hnorm : ‖f - g‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hfg
    refine ⟨g, hSfinite.mem_toFinset.mpr hg, ?_⟩
    intro x
    have h := (ContinuousMap.norm_coe_le_norm (f - g) x).trans_lt hnorm
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using h

end NavierStokes
