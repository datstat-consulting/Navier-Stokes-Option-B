import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic

/-!
# The annular commutator split

The exact identity retains the transition term for a smooth cutoff in
`eq:interface-E10-commutator-identity` of FINAL_LASTPASS. The projected
equation bounds this term in the norm used for the other residuals.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

/-- Any continuous symbol with a zero and a one has a transition value.
    This applies to a continuous real symbol on the full frequency space. -/
theorem continuous_cutoff_has_transition {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {p : E → ℝ} (hp : Continuous p) {x y : E} (hx : p x = 0) (hy : p y = 1) :
    ∃ z, p z = 1 / 2 := by
  have hmid : (1 / 2 : ℝ) ∈ Icc (p x) (p y) := by rw [hx, hy]; constructor <;> norm_num
  obtain ⟨z, _, hz⟩ :=
    (isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ y) hp.continuousOn) hmid
  exact ⟨z, hz⟩

/-- The pointwise symbol of `P (I - P)` is nonzero somewhere for every
    continuous annular cutoff taking the values zero and one. -/
theorem smooth_annular_cutoff_has_nonzero_transition
    {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {p : E → ℝ} (hp : Continuous p) {x y : E} (hx : p x = 0) (hy : p y = 1) :
    ∃ z, p z * (1 - p z) = 1 / 4 := by
  obtain ⟨z, hz⟩ := continuous_cutoff_has_transition hp hx hy
  exact ⟨z, by rw [hz]; norm_num⟩

/-- Exact decomposition of `P D (I-P)`, including the term lost if a smooth
    cutoff is treated as an idempotent projection. -/
theorem annular_commutator_split {M : Type*} [AddCommGroup M] (P D : M →+ M) (w : M) :
    P (D (w - P w)) =
      P (D (w - P w) - (D w - P (D w))) + P (D w - P (D w)) := by
  rw [← map_add, sub_add_cancel]

/-- With a smooth cutoff, the extra term can be bounded by the exact
    projected equation for `P (D w)`. This estimate does not use idempotence. -/
theorem annular_commutator_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (D : E →+ E) (w : E) :
    ‖P (D (w - P w))‖ ≤ ‖P (D (w - P w) - (D w - P (D w)))‖ +
      (1 + ‖P‖) * ‖P (D w)‖ := by
  have hsplit := annular_commutator_split P.toAddMonoidHom D w
  change P (D (w - P w)) =
    P (D (w - P w) - (D w - P (D w))) + P (D w - P (D w)) at hsplit
  calc
    ‖P (D (w - P w))‖ ≤ ‖P (D (w - P w) - (D w - P (D w)))‖ + ‖P (D w - P (D w))‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [map_sub, add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (P.le_opNorm (P (D w))))

/-- Projecting the localized equation before splitting off the annular collar gives the
    right-hand side that enters the transition bound. -/
theorem annular_projected_masked_equation {E : Type*} [AddCommGroup E]
    (P Q D : E →+ E) (B : E →+ (E →+ E)) (v source : E)
    (heq : D v + B v v = source) :
    let w := Q v
    let z := v - w
    P (D w) = P (D w - Q (D v)) - P (B w w) - P (Q (B w w) - B w w) -
      P (Q (B w z)) - P (Q (B z w)) - P (Q (B z z)) + P (Q source) := by
  let w := Q v
  let z := v - w
  change P (D w) = P (D w - Q (D v)) - P (B w w) - P (Q (B w w) - B w w) -
    P (Q (B w z)) - P (Q (B z w)) - P (Q (B z z)) + P (Q source)
  have hv : w + z = v := by dsimp [z]; abel
  have hB : B v v = B w w + B w z + B z w + B z z := by
    calc
      _ = B (w + z) (w + z) := by rw [hv]
      _ = _ := by simp only [map_add, AddMonoidHom.add_apply]; abel
  have hD : D v = source - (B w w + B w z + B z w + B z z) := by
    rw [← hB]
    exact eq_sub_of_add_eq heq
  calc
    _ = P (D w - Q (D v)) + P (Q (D v)) := by rw [← map_add, sub_add_cancel]
    _ = _ := by rw [hD]; simp only [map_sub, map_add]; abel

/-- The projected right-hand side controls the transition term in the same norm as the
    commutator. Only the values from the smooth equation need belong to the normed space. -/
theorem annular_transition_bound_of_projected_equation {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : E →L[ℝ] E)
    {comm projected core : E} (S : Finset ι) (residual : ι → E)
    (heq : projected = core + ∑ i ∈ S, residual i) :
    ‖comm + (projected - P projected)‖ ≤
      ‖comm‖ + (1 + ‖P‖) * (‖core‖ + ∑ i ∈ S, ‖residual i‖) := by
  have hprojected : ‖projected‖ ≤ ‖core‖ + ∑ i ∈ S, ‖residual i‖ := by
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le S residual))
  have htransition : ‖projected - P projected‖ ≤ (1 + ‖P‖) * ‖projected‖ := by
    rw [add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (P.le_opNorm projected))
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (htransition.trans (mul_le_mul_of_nonneg_left hprojected (by positivity))))

/-- The transition in the collar equation obeys the same time-norm
    bound as its projected right-hand side, with a cutoff norm factor. -/
theorem memLp_eLpNorm_annularTransition_of_projected_equation {T E ι : Type*}
    [MeasurableSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure T} {p : ℝ≥0∞} (hp : 1 ≤ p) (P : E →L[ℝ] E)
    {comm projected core : T → E} (S : Finset ι) (residual : ι → T → E)
    (hcomm : MemLp comm p μ) (hcore : MemLp core p μ)
    (hresidual : ∀ i ∈ S, MemLp (residual i) p μ)
    (heq : projected =ᵐ[μ] core + ∑ i ∈ S, residual i) :
    let err (t : T) := comm t + (projected t - P (projected t))
    MemLp err p μ ∧ eLpNorm err p μ ≤
      eLpNorm comm p μ +
        ENNReal.ofReal (1 + ‖P‖) * (eLpNorm core p μ + ∑ i ∈ S, eLpNorm (residual i) p μ) := by
  intro err
  let rhs := ∑ i ∈ S, residual i
  have hsum : MemLp rhs p μ := by
    have he : (fun t => ∑ i ∈ S, residual i t) = rhs := by
      funext t
      simp only [rhs, Finset.sum_apply]
    rw [← he]
    exact memLp_finset_sum S hresidual
  have hproj : MemLp projected p μ := (memLp_congr_ae heq).mpr (hcore.add hsum)
  have hnorm : eLpNorm projected p μ ≤ (eLpNorm core p μ + ∑ i ∈ S, eLpNorm (residual i) p μ) := by
    rw [eLpNorm_congr_ae heq]
    exact (eLpNorm_add_le hcore.aestronglyMeasurable hsum.aestronglyMeasurable hp).trans
      (add_le_add le_rfl (eLpNorm_sum_le (fun i hi => (hresidual i hi).aestronglyMeasurable) hp))
  let Q := ContinuousLinearMap.id ℝ E - P
  let a := 1 + ‖P‖
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hQ : ‖Q‖ ≤ a := (norm_sub_le _ _).trans
    (add_le_add (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1) le_rfl)
  have htrans : MemLp (Q ∘ projected) p μ := Q.comp_memLp' hproj
  have hle : ∀ᵐ t ∂μ, ‖(Q ∘ projected) t‖ ≤ ‖(a • projected) t‖ :=
    Eventually.of_forall fun t => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha]
      exact Q.le_of_opNorm_le hQ (projected t)
  have hT := eLpNorm_mono_ae (p := p) hle
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg ha] at hT
  change MemLp (comm + Q ∘ projected) p μ ∧ eLpNorm (comm + Q ∘ projected) p μ ≤ _
  exact ⟨hcomm.add htrans,
    (eLpNorm_add_le hcomm.aestronglyMeasurable htrans.aestronglyMeasurable hp).trans
      (add_le_add le_rfl (hT.trans (mul_le_mul_right hnorm _)))⟩

/-- Nested cutoffs restore the cancellation when the outer mask is one
    on the support of the inner mask. -/
theorem nested_cutoff_no_transition {E : Type*} {inner outer : E → ℝ}
    (h : ∀ ξ, inner ξ ≠ 0 → outer ξ = 1) (ξ : E) : inner ξ * (1 - outer ξ) = 0 := by
  by_cases hi : inner ξ = 0
  · simp [hi]
  · simp [h ξ hi]

theorem annular_commutator_split_nested {M : Type*} [AddCommGroup M]
    (P Q D : M →+ M) (h : ∀ w, P (Q w) = P w) (w : M) :
    P (D (w - Q w)) = P (D (w - Q w) - (D w - Q (D w))) := by
  rw [map_sub P, map_sub P, h, sub_self, sub_zero]

end NavierStokes
