import ExpandingAntiWickCollarTail

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

/-- Nonnegative integrable work over a union is at most the sum of the
    work over its two parts. -/
theorem nonnegative_setIntegral_union_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ)
    (hf : Integrable f μ) (hnonneg : ∀ x, 0 ≤ f x)
    (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (∫ x in s ∪ t, f x ∂μ) ≤ (∫ x in s, f x ∂μ) + ∫ x in t, f x ∂μ := by
  have hdisj : Disjoint s (t \ s) := by
    apply Set.disjoint_left.mpr
    intro x hxs hxt
    exact hxt.2 hxs
  have heq : s ∪ (t \ s) = s ∪ t := by
    ext x
    simp only [mem_union, mem_diff]
    tauto
  have hparts := setIntegral_union hdisj (ht.diff hs) hf.integrableOn hf.integrableOn
  rw [heq] at hparts
  have hbound : (∫ x in t \ s, f x ∂μ) ≤ ∫ x in t, f x ∂μ :=
    setIntegral_mono_set hf.integrableOn (Filter.Eventually.of_forall hnonneg)
      (Filter.Eventually.of_forall fun x hx => hx.1)
  linarith only [hparts, hbound]

/-- A charged phase-space tail covered by three measurable regions gives
    at least one third of its charge to one region. -/
theorem charged_phaseTail_has_component
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ)
    (hf : Integrable f μ) (hnonneg : ∀ x, 0 ≤ f x)
    (core s t v : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) (hv : MeasurableSet v)
    (hcover : coreᶜ ⊆ (s ∪ t) ∪ v) {δ : ℝ}
    (hcharge : δ ≤ ∫ x in coreᶜ, f x ∂μ) :
    δ / 3 ≤ (∫ x in s, f x ∂μ) ∨ δ / 3 ≤ (∫ x in t, f x ∂μ) ∨
      δ / 3 ≤ ∫ x in v, f x ∂μ := by
  have hmono : (∫ x in coreᶜ, f x ∂μ) ≤ ∫ x in (s ∪ t) ∪ v, f x ∂μ :=
    setIntegral_mono_set hf.integrableOn (Filter.Eventually.of_forall hnonneg)
      (Filter.Eventually.of_forall hcover)
  have hfirst := nonnegative_setIntegral_union_le f hf hnonneg (s ∪ t) v (hs.union ht) hv
  have hsecond := nonnegative_setIntegral_union_le f hf hnonneg s t hs ht
  by_cases h₁ : δ / 3 ≤ ∫ x in s, f x ∂μ
  · exact Or.inl h₁
  by_cases h₂ : δ / 3 ≤ ∫ x in t, f x ∂μ
  · exact Or.inr (Or.inl h₂)
  · right
    right
    have h₁' := lt_of_not_ge h₁
    have h₂' := lt_of_not_ge h₂
    linarith

end NavierStokes
