import HilbertProjectedGenerator

open Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3000000 in
/-- A coercive projected equation has a backward adjoint which stays in
    the projected range, even if the unprojected operator does not. -/
theorem exists_backward_projected_hilbert_adjoint
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    (Q : E →L[ℝ] E) (hQadj : Q.adjoint = Q)
    (hQidem : ∀ x, Q (Q x) = Q x)
    (B : ℝ → E →L[ℝ] E) (hB : ContinuousOn B (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x, Q x = x → κ * ‖x‖ ^ 2 ≤ ⟪x, B t x⟫_ℝ)
    (φ : E) (hφ : Q φ = φ) :
    ∃ z : ℝ → E, z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z
        ((hilbertPaddedGalerkinOperator Q (B t) κ).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, Q (z t) = z t) ∧
      ∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp (-κ * (b - t)) * ‖φ‖ := by
  let W : Submodule ℝ E := (Q - ContinuousLinearMap.id ℝ E).ker
  have hmem (x : E) : x ∈ W ↔ Q x = x := by
    change (Q - ContinuousLinearMap.id ℝ E) x = 0 ↔ Q x = x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
  have hclosed : IsClosed (W : Set E) :=
    (Q - ContinuousLinearMap.id ℝ E).isClosed_ker
  letI : CompleteSpace W := hclosed.completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  let A (t : ℝ) := hilbertPaddedGalerkinOperator Q (B t) κ
  have hA : ContinuousOn A (Icc a b) :=
    (continuousOn_const.clm_comp (hB.clm_comp continuousOn_const)).add continuousOn_const
  have hAcoercive (t : ℝ) (ht : t ∈ Icc a b) (x : E) :
      κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ :=
    hilbertPaddedGalerkinOperator_coercive_of_fixed Q (B t) κ hQadj hQidem (hcoercive t ht) x
  obtain ⟨z, hzterm, hz, hdecay⟩ := exists_backward_hilbert_adjoint hab hκ A hA hAcoercive φ
  refine ⟨z, hzterm, hz, ?_, hdecay⟩
  have hAW (t : ℝ) (_ht : t ∈ Icc a b) (x : E) (hx : x ∈ W) : (A t).adjoint x ∈ W := by
    apply (hmem _).mpr
    exact hilbertPaddedGalerkinOperator_adjoint_fixed Q (B t) κ hQadj hQidem ((hmem x).mp hx)
  have hzW := hilbert_adjoint_mem_invariant_subspace hab hκ W A hAcoercive hAW
    z φ ((hmem φ).mpr hφ) hzterm hz
  intro t ht
  exact (hmem _).mp (hzW t ht)

set_option maxHeartbeats 3000000 in
/-- A closed annular subspace supplies its own orthogonal projector. The
    backward adjoint of the compressed operator remains in that subspace. -/
theorem exists_backward_subspace_hilbert_adjoint
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 ≤ κ)
    (W : Submodule ℝ E) (hW : IsClosed (W : Set E))
    (B : ℝ → E →L[ℝ] E) (hB : ContinuousOn B (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x ∈ W, κ * ‖x‖ ^ 2 ≤ ⟪x, B t x⟫_ℝ)
    (φ : E) (hφ : φ ∈ W) :
    ∃ (P : E →L[ℝ] E) (z : ℝ → E),
      (∀ x, P x = x ↔ x ∈ W) ∧ z b = φ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt z
        ((hilbertPaddedGalerkinOperator P (B t) κ).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, z t ∈ W) ∧
      ∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp (-κ * (b - t)) * ‖φ‖ := by
  letI : CompleteSpace W := hW.completeSpace_coe
  letI : W.HasOrthogonalProjection := inferInstance
  let P := W.starProjection
  have hP : P.adjoint = P := W.starProjection_isSymmetric.clm_adjoint_eq
  have hPid (x : E) : P (P x) = P x :=
    (Submodule.starProjection_eq_self_iff).2 (W.starProjection_apply_mem x)
  have hfix (x : E) : P x = x ↔ x ∈ W := Submodule.starProjection_eq_self_iff
  have hcoercive' (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : P x = x) :
      κ * ‖x‖ ^ 2 ≤ ⟪x, B t x⟫_ℝ := hcoercive t ht x ((hfix x).mp hx)
  obtain ⟨z, hzterm, hz, hzfixed, hzdecay⟩ :=
    exists_backward_projected_hilbert_adjoint hab hκ P hP hPid B hB hcoercive' φ ((hfix φ).mpr hφ)
  refine ⟨P, z, hfix, hzterm, hz, ?_, hzdecay⟩
  intro t ht
  exact (hfix _).mp (hzfixed t ht)

end NavierStokes
