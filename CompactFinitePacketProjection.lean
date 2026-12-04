import RestrictedPacketSynthesis

open Filter Set
open scoped Topology

namespace NavierStokes

/-- A compact family admits one finite-dimensional orthogonal projection
    with uniform error whenever it lies in the closure of the prescribed
    packet-test class. -/
theorem exists_finite_packet_projection_of_compact
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K D : Set H) (hK : IsCompact K) (hD : K ⊆ closure D) {ε : ℝ} (hε : 0 < ε) :
    ∃ centers : Finset H, (∀ z ∈ centers, z ∈ D) ∧
      let V := Submodule.span ℝ (↑centers : Set H)
      letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
      ∀ x ∈ K, ‖x - V.starProjection x‖ < ε := by
  classical
  let U (z : D) : Set H := Metric.ball z.1 ε
  have hU (z : D) : IsOpen (U z) := Metric.isOpen_ball
  have hcover : K ⊆ ⋃ z : D, U z := by
    intro x hx
    obtain ⟨z, hzD, hxz⟩ := (Metric.mem_closure_iff.mp (hD hx)) ε hε
    exact mem_iUnion.mpr ⟨⟨z, hzD⟩, Metric.mem_ball.mpr hxz⟩
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover U hU hcover
  let centers : Finset H := I.image Subtype.val
  let V := Submodule.span ℝ (↑centers : Set H)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
  refine ⟨centers, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, _hw, rfl⟩ := Finset.mem_image.mp hz
    exact w.2
  · change ∀ x ∈ K, ‖x - V.starProjection x‖ < ε
    intro x hx
    obtain ⟨z, hzI, hxz⟩ := mem_iUnion₂.mp (hI hx)
    have hzV : z.1 ∈ V := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hzI))
    have hlower : BddBelow (Set.range (fun v : V => ‖x - (v : H)‖)) :=
      ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩
    have hminimal : ‖x - V.starProjection x‖ ≤ ‖x - z.1‖ := by
      rw [V.starProjection_minimal x]
      exact ciInf_le hlower ⟨z.1, hzV⟩
    exact hminimal.trans_lt (by simpa only [dist_eq_norm] using Metric.mem_ball.mp hxz)

end NavierStokes
