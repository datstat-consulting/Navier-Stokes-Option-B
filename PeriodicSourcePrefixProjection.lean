import AnnularRecurrentOwnership

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Classical

namespace NavierStokes

set_option maxHeartbeats 4000000

/-- The finite Fourier subspace of the physical bilinear source. -/
noncomputable def physicalSourceFourierSpan (D : Finset PeriodicSourceIndex) : Submodule ℂ PhysicalPeriodicSource :=
  Submodule.span ℂ (physicalPeriodicSourceBasis '' (↑D : Set PeriodicSourceIndex))

noncomputable instance physicalSourceFourierSpan_finiteDimensional (D : Finset PeriodicSourceIndex) :
    FiniteDimensional ℂ (physicalSourceFourierSpan D) :=
  FiniteDimensional.span_of_finite ℂ (D.finite_toSet.image physicalPeriodicSourceBasis)

/-- Orthogonal projection to a finite set of two-input Fourier modes. -/
noncomputable def physicalSourceFourierProjection (D : Finset PeriodicSourceIndex) :
    PhysicalPeriodicSource →L[ℂ] PhysicalPeriodicSource :=
  (physicalSourceFourierSpan D).starProjection

theorem physicalSourceFourierProjection_mem (D : Finset PeriodicSourceIndex) (F : PhysicalPeriodicSource) :
    physicalSourceFourierProjection D F ∈ physicalSourceFourierSpan D := by
  change (physicalSourceFourierSpan D).starProjection F ∈ physicalSourceFourierSpan D
  rw [Submodule.starProjection_apply]
  exact ((physicalSourceFourierSpan D).orthogonalProjection F).property

theorem norm_physicalSourceFourierProjection_le (D : Finset PeriodicSourceIndex) (F : PhysicalPeriodicSource) :
    ‖physicalSourceFourierProjection D F‖ ≤ ‖F‖ :=
  (physicalSourceFourierSpan D).norm_starProjection_apply_le F

theorem physicalSourceFourierProjection_eq_of_mem (D : Finset PeriodicSourceIndex)
    {F : PhysicalPeriodicSource} (hF : F ∈ physicalSourceFourierSpan D) :
    physicalSourceFourierProjection D F = F := by
  exact (Submodule.starProjection_eq_self_iff).2 hF

theorem norm_sub_physicalSourceFourierProjection_le_of_mem (D : Finset PeriodicSourceIndex)
    (F G : PhysicalPeriodicSource) (hG : G ∈ physicalSourceFourierSpan D) :
    ‖F - physicalSourceFourierProjection D F‖ ≤ 2 * ‖F - G‖ := by
  have hfix := physicalSourceFourierProjection_eq_of_mem D hG
  have heq : F - physicalSourceFourierProjection D F =
      (F - G) - physicalSourceFourierProjection D (F - G) := by
    rw [map_sub, hfix]
    abel
  rw [heq]
  calc
    _ ≤ ‖F - G‖ + ‖physicalSourceFourierProjection D (F - G)‖ := norm_sub_le _ _
    _ ≤ ‖F - G‖ + ‖F - G‖ := add_le_add le_rfl (norm_physicalSourceFourierProjection_le D (F - G))
    _ = _ := by ring

/-- A single finite Fourier projection approximates every point of a
    compact family of physical source vectors. -/
theorem exists_physicalSourceFourierProjection_uniform {K : Set PhysicalPeriodicSource}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Finset PeriodicSourceIndex, ∀ F ∈ K, ‖F - physicalSourceFourierProjection D F‖ < ε := by
  let δ := ε / 8
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨C, hCfin, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded δ hδ
  have happrox (F : PhysicalPeriodicSource) : ∃ D : Finset PeriodicSourceIndex,
      ‖F - ∑ i ∈ D, physicalPeriodicSourceBasis.repr F i • physicalPeriodicSourceBasis i‖ < δ := by
    have h := (Metric.tendsto_nhds.mp (physicalPeriodicSourceBasis.hasSum_repr F)) δ hδ
    obtain ⟨D, hD⟩ := h.exists
    refine ⟨D, ?_⟩
    simpa only [dist_eq_norm, norm_sub_rev] using hD
  choose sets hsets using happrox
  let D := hCfin.toFinset.biUnion sets
  refine ⟨D, ?_⟩
  intro F hF
  obtain ⟨G, hGC, hFG⟩ : ∃ G ∈ C, F ∈ Metric.ball G δ := by
    simpa only [Set.mem_iUnion, exists_prop] using hcover hF
  let H := ∑ i ∈ sets G, physicalPeriodicSourceBasis.repr G i • physicalPeriodicSourceBasis i
  have hH : H ∈ physicalSourceFourierSpan D := by
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨i, ?_, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨G, hCfin.mem_toFinset.mpr hGC, hi⟩
  have hnear : ‖F - G‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hFG
  have hnearG : ‖G - H‖ < δ := hsets G
  have hFH : ‖F - H‖ < 2 * δ := by
    have htriangle : ‖F - H‖ ≤ ‖F - G‖ + ‖G - H‖ := by
      simpa only [dist_eq_norm] using dist_triangle F G H
    have h := htriangle.trans_lt (add_lt_add hnear hnearG)
    linarith
  have hbound := norm_sub_physicalSourceFourierProjection_le_of_mem D F H hH
  have hsmall : 2 * (2 * δ) < ε := by dsimp only [δ]; linarith
  exact hbound.trans_lt ((mul_lt_mul_of_pos_left hFH (by norm_num)).trans_le hsmall.le)

/-- The physical source on any closed regular prefix admits one uniform
    finite Fourier approximation. -/
theorem SolvesOn.exists_prefix_physicalSourceFourierProjection
    {T ν s ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hs : s < T) (hε : 0 < ε) :
    ∃ D : Finset PeriodicSourceIndex, ∀ t ∈ Icc 0 s,
      ‖normalizedFourierSourceAt hu zero_lt_one 0 t -
        physicalSourceFourierProjection D (normalizedFourierSourceAt hu zero_lt_one 0 t)‖ < ε := by
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hK : IsCompact (F '' Icc 0 s) :=
    isCompact_Icc.image_of_continuousOn (hu.continuousOn_physicalPeriodicSource hs)
  obtain ⟨D, hD⟩ := exists_physicalSourceFourierProjection_uniform hK hε
  exact ⟨D, fun t ht => hD (F t) (mem_image_of_mem F ht)⟩

end NavierStokes
