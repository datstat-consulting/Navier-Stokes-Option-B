import RootMaskedResidualCoordinateLedger
import RootResidualRegistryDual

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- A finite stage of a norming registry controls the signed remainder of
    each mask insertion if the actual transition discrepancies lie in the
    stage's compact residual class. The resulting ledger exhausts the full
    residual through the last insertion and its single terminal boundary. -/
theorem exists_finite_registry_for_signed_maskedMomentumResidual_prefix
    {X H E ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [AddCommGroup E] {μ : Measure X}
    (test : ι → Lp H 4 μ) (hcover : ∀ φ : Lp H 4 μ, ‖φ‖ = 1 → φ ∈ closure (range test))
    (K : ℕ → Set (Lp H (4 / 3) μ)) (hK : ∀ j, IsCompact (K j))
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ tests : ℕ → Finset ι,
      ∀ (D : E →+ Lp H (4 / 3) μ) (B : E →+ (E →+ Lp H (4 / 3) μ))
        (Q : ℕ → E →+ E) (v : E) (start : Lp H (4 / 3) μ) (boundary : ℕ → Lp H (4 / 3) μ) (N : ℕ),
        let remainder (j : ℕ) := maskedMomentumResidualIncrement D B (Q j v) (Q (j + 1) v - Q j v) -
          (boundary (j + 1) - boundary j)
        maskedMomentumResidual D (Q 0) B v = start + boundary 0 →
        (∀ j < N, remainder j ∈ K j) →
        (∀ j < N, ∀ i ∈ tests j, (∫ t, ⟪remainder j t, test i t⟫_ℝ ∂μ) ≤ ε j / 2) →
        maskedMomentumResidual D (Q N) B v = start + (∑ j ∈ Finset.range N, remainder j) + boundary N ∧
          ∀ j < N, ‖remainder j‖ < ε j := by
  classical
  choose tests htests using fun j => exists_finite_rootResidual_registry_on_compact test hcover
    (K j) (hK j) (hε j)
  refine ⟨tests, ?_⟩
  intro D B Q v start boundary N remainder hstart hmem hpair
  constructor
  · apply maskedMomentumResidual_prefix_of_advancing_boundary D B Q v boundary remainder start N hstart
    intro j _
    exact (sub_add_cancel _ _).symm
  · intro j hj
    by_contra! hlarge
    obtain ⟨i, hi, hdetect⟩ := htests j (remainder j) (hmem j hj) hlarge
    exact (not_lt_of_ge (hpair j hj i hi)) hdetect

/-- When the active event universe is fixed and finite, the same finite
    norming stage can be chosen for every eligible signed hull residual
    at that depth. -/
theorem exists_finite_registry_for_signed_maskedMomentumResidual_hulls
    {X H E ι α : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [AddCommGroup E] {μ : Measure X}
    (test : ι → Lp H 4 μ) (hcover : ∀ φ : Lp H 4 μ, ‖φ‖ = 1 → φ ∈ closure (range test))
    (hulls : Finset α)
    (D : α → E →+ Lp H (4 / 3) μ) (B : α → E →+ (E →+ Lp H (4 / 3) μ))
    (Q : α → ℕ → E →+ E) (v : α → E) (start : α → Lp H (4 / 3) μ)
    (boundary : α → ℕ → Lp H (4 / 3) μ) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) :
    let remainder (a : α) (j : ℕ) :=
      maskedMomentumResidualIncrement (D a) (B a) (Q a j (v a)) (Q a (j + 1) (v a) - Q a j (v a)) -
        (boundary a (j + 1) - boundary a j)
    ∃ tests : ℕ → Finset ι, ∀ a ∈ hulls, ∀ N : ℕ,
      maskedMomentumResidual (D a) (Q a 0) (B a) (v a) = start a + boundary a 0 →
      (∀ j < N, ∀ i ∈ tests j, (∫ t, ⟪remainder a j t, test i t⟫_ℝ ∂μ) ≤ ε j / 2) →
      maskedMomentumResidual (D a) (Q a N) (B a) (v a) =
        start a + (∑ j ∈ Finset.range N, remainder a j) + boundary a N ∧
      ∀ j < N, ‖remainder a j‖ < ε j := by
  intro remainder
  let K (j : ℕ) := (fun a => remainder a j) '' (hulls : Set α)
  have hK (j : ℕ) : IsCompact (K j) := (hulls.finite_toSet.image _).isCompact
  obtain ⟨tests, htests⟩ := exists_finite_registry_for_signed_maskedMomentumResidual_prefix (E := E)
    test hcover K hK ε hε
  refine ⟨tests, fun a ha N hstart hpair => ?_⟩
  exact htests (D a) (B a) (Q a) (v a) (start a) (boundary a) N hstart
    (fun _ _ => ⟨a, ha, rfl⟩) hpair

end NavierStokes
