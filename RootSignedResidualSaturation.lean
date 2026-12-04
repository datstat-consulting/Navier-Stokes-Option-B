import RootFiniteRegistryResidualLedger
import RootSmoothResidualRegistry
import RegistrySaturation

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- Strict replacements at failed tests produce a finite history ending
    in the signed residual norm bound. -/
theorem exists_signed_maskedMomentumResidual_saturation
    {X H E ι α : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [AddCommGroup E] {μ : Measure X}
    (test : ι → Lp H 4 μ) (hcover : ∀ φ : Lp H 4 μ, ‖φ‖ = 1 → φ ∈ closure (range test))
    (hulls : Finset α) (N : α → ℕ)
    (D : α → E →+ Lp H (4 / 3) μ) (B : α → E →+ (E →+ Lp H (4 / 3) μ))
    (Q : α → ℕ → E →+ E) (v : α → E) (start : α → Lp H (4 / 3) μ)
    (boundary : α → ℕ → Lp H (4 / 3) μ) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
    (hstart : ∀ a ∈ hulls, maskedMomentumResidual (D a) (Q a 0) (B a) (v a) = start a + boundary a 0)
    (rank : α → ℕ) (limit : ℕ) (hbound : ∀ a ∈ hulls, rank a ≤ limit) (step : α → α → Prop) :
    let remainder (a : α) (j : ℕ) :=
      maskedMomentumResidualIncrement (D a) (B a) (Q a j (v a)) (Q a (j + 1) (v a) - Q a j (v a)) -
        (boundary a (j + 1) - boundary a j)
    ∃ tests : ℕ → Finset ι,
      (∀ a ∈ hulls, ∀ j < N a, ∀ i ∈ tests j, ε j / 2 < (∫ t, ⟪remainder a j t, test i t⟫_ℝ ∂μ) →
        ∃ b ∈ hulls, step a b ∧ rank a < rank b) →
      ∀ initial ∈ hulls, ∃ history : List α,
        (initial :: history).IsChain step ∧ (∀ a ∈ initial :: history, a ∈ hulls) ∧
        history.length ≤ limit - rank initial ∧
        let a := (initial :: history).getLast (by simp)
        maskedMomentumResidual (D a) (Q a (N a)) (B a) (v a) =
          start a + (∑ j ∈ Finset.range (N a), remainder a j) + boundary a (N a) ∧
        ∀ j < N a, ‖remainder a j‖ < ε j := by
  classical
  intro remainder
  obtain ⟨tests, htests⟩ := exists_finite_registry_for_signed_maskedMomentumResidual_hulls
    test hcover hulls D B Q v start boundary ε hε
  refine ⟨tests, fun hbad initial hinit => ?_⟩
  let passes (a : α) := ∀ j < N a, ∀ i ∈ tests j,
    (∫ t, ⟪remainder a j t, test i t⟫_ℝ ∂μ) ≤ ε j / 2
  have hadvance (a : α) (ha : a ∈ hulls) : passes a ∨ ∃ b, step a b ∧ b ∈ hulls ∧ rank a < rank b := by
    by_cases hpass : passes a
    · exact Or.inl hpass
    · let failed (j : ℕ) := j < N a ∧ ∃ i ∈ tests j,
        ε j / 2 < ∫ t, ⟪remainder a j t, test i t⟫_ℝ ∂μ
      have hExists : ∃ j, failed j := by
        dsimp only [passes] at hpass
        push Not at hpass
        exact hpass
      let j := Nat.find hExists
      obtain ⟨hj, i, hi, hcross⟩ : failed j := Nat.find_spec hExists
      obtain ⟨b, hb, hab, hrank⟩ := hbad a ha j hj i hi hcross
      exact Or.inr ⟨b, hab, hb, hrank⟩
  obtain ⟨history, hchain, hvalid, hpass, hlength⟩ :=
    exists_finite_saturation_chain rank limit (· ∈ hulls) passes step hbound hadvance initial hinit
  let a := (initial :: history).getLast (by simp)
  have ha : a ∈ hulls := hvalid a (List.getLast_mem (by simp))
  exact ⟨history, hchain, hvalid, hlength, htests a ha (N a) (hstart a ha) hpass⟩

/-- One countable smooth unit registry supplies every finite detecting stage
    of the signed saturation. The tests passed to the strict replacement
    rule therefore admit the smooth representatives used by the local adjoint. -/
theorem exists_rootSmooth_signed_maskedMomentumResidual_saturation
    {H E α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [AddCommGroup E]
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] [SecondCountableTopology (Lp H 4 μ)]
    (hulls : Finset α) (N : α → ℕ)
    (D : α → E →+ Lp H (4 / 3) μ) (B : α → E →+ (E →+ Lp H (4 / 3) μ))
    (Q : α → ℕ → E →+ E) (v : α → E) (start : α → Lp H (4 / 3) μ)
    (boundary : α → ℕ → Lp H (4 / 3) μ) (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
    (hstart : ∀ a ∈ hulls, maskedMomentumResidual (D a) (Q a 0) (B a) (v a) = start a + boundary a 0)
    (rank : α → ℕ) (limit : ℕ) (hbound : ∀ a ∈ hulls, rank a ≤ limit) (step : α → α → Prop) :
    let remainder (a : α) (j : ℕ) :=
      maskedMomentumResidualIncrement (D a) (B a) (Q a j (v a)) (Q a (j + 1) (v a) - Q a j (v a)) -
        (boundary a (j + 1) - boundary a j)
    ∃ registry : Set (Lp H 4 μ), registry.Countable ∧ registry ⊆ rootSmoothResidualTimeTests μ ∧
      ∃ tests : ℕ → Finset registry,
        (∀ a ∈ hulls, ∀ j < N a, ∀ i ∈ tests j, ε j / 2 < (∫ t, ⟪remainder a j t, i.val t⟫_ℝ ∂μ) →
          ∃ b ∈ hulls, step a b ∧ rank a < rank b) →
        ∀ initial ∈ hulls, ∃ history : List α,
          (initial :: history).IsChain step ∧ (∀ a ∈ initial :: history, a ∈ hulls) ∧
          history.length ≤ limit - rank initial ∧
          let a := (initial :: history).getLast (by simp)
          maskedMomentumResidual (D a) (Q a (N a)) (B a) (v a) =
            start a + (∑ j ∈ Finset.range (N a), remainder a j) + boundary a (N a) ∧
          ∀ j < N a, ‖remainder a j‖ < ε j := by
  intro remainder
  obtain ⟨registry, hCount, hSmooth, hDense⟩ := exists_countable_rootSmoothResidual_registry (H := H) (μ := μ)
  have hcover (φ : Lp H 4 μ) (hφ : ‖φ‖ = 1) : φ ∈ closure (range (Subtype.val : registry → Lp H 4 μ)) := by
    rw [Subtype.range_coe]
    exact hDense φ hφ
  exact ⟨registry, hCount, hSmooth,
    exists_signed_maskedMomentumResidual_saturation Subtype.val hcover hulls N D B Q v start boundary ε hε
      hstart rank limit hbound step⟩

end NavierStokes
