import CompactTerminalTrace
import TotallyBoundedWorkFamilyRestartRegistries

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

/-- Uniformly bounded, uniformly equicontinuous real traces on a compact
    metric domain form a totally bounded family in the uniform norm. -/
theorem totallyBounded_range_of_uniformTraceBounds
    {X ι : Type*} [MetricSpace X] [CompactSpace X]
    (primitive : ι → C(X, ℝ)) {M : ℝ}
    (hbound : ∀ i x, ‖primitive i x‖ ≤ M)
    (hequi : UniformEquicontinuous (fun i x => primitive i x)) :
    TotallyBounded (range primitive) := by
  let U (i : ι) : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.mkOfCompact (primitive i)
  have hcompact : IsCompact (closure (range U)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M) (isCompact_closedBall _ _)
    · rintro _ x ⟨i, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right, U,
        BoundedContinuousFunction.mkOfCompact_apply] using hbound i x
    · apply UniformEquicontinuous.equicontinuous
      refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
      obtain ⟨δ, hδ, hmod⟩ := Metric.uniformEquicontinuous_iff.mp hequi ε hε
      refine ⟨δ, hδ, fun x y hxy f => ?_⟩
      obtain ⟨i, hi⟩ := f.property
      have h := hmod x y hxy i
      change dist (U i x) (U i y) < ε at h
      exact hi ▸ h
  let toContinuous (v : BoundedContinuousFunction X ℝ) := v.toContinuousMap
  have hnorm (v w : BoundedContinuousFunction X ℝ) :
      ‖toContinuous v - toContinuous w‖ ≤ ‖v - w‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg (v - w))).mpr
    intro x
    have h := BoundedContinuousFunction.norm_coe_le_norm (v - w) x
    simpa only [toContinuous, ContinuousMap.sub_apply, BoundedContinuousFunction.coe_sub,
      Pi.sub_apply] using h
  have hlip : LipschitzWith 1 toContinuous := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simpa only [one_mul, dist_eq_norm, NNReal.coe_one] using hnorm v w
  have htotal := (hcompact.totallyBounded.subset subset_closure).image hlip.uniformContinuous
  have himage : toContinuous '' range U = range primitive := by
    ext f
    constructor
    · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨U i, ⟨i, rfl⟩, rfl⟩
  rwa [himage] at htotal

end NavierStokes
