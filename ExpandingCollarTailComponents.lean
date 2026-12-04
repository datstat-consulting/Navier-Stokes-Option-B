import PhaseTailComponentSplit

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

/-- Mass outside the expanding phase-space collar produces a spatial,
    low-frequency, or high-frequency tail with one third of the charge. -/
theorem charged_expandingCollarTail_has_component
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure (E × E)} (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (m : ℕ) (u : H) {δ : ℝ}
    (hcharge : δ ≤ ∫ z in (expandingAntiWickCollar (E := E) m)ᶜ, ‖V u z‖ ^ 2 ∂μ) :
    δ / 3 ≤ (∫ z in {z : E × E | antiWickMaskRadius m < ‖z.1‖}, ‖V u z‖ ^ 2 ∂μ) ∨
    δ / 3 ≤ (∫ z in {z : E × E | ‖z.2‖ < (antiWickMaskRadius m)⁻¹}, ‖V u z‖ ^ 2 ∂μ) ∨
    δ / 3 ≤ ∫ z in {z : E × E | antiWickMaskRadius m < ‖z.2‖}, ‖V u z‖ ^ 2 ∂μ := by
  let spatial : Set (E × E) := {z | antiWickMaskRadius m < ‖z.1‖}
  let low : Set (E × E) := {z | ‖z.2‖ < (antiWickMaskRadius m)⁻¹}
  let high : Set (E × E) := {z | antiWickMaskRadius m < ‖z.2‖}
  have hs : MeasurableSet spatial := (isOpen_lt continuous_const continuous_fst.norm).measurableSet
  have hl : MeasurableSet low := (isOpen_lt continuous_snd.norm continuous_const).measurableSet
  have hh : MeasurableSet high := (isOpen_lt continuous_const continuous_snd.norm).measurableSet
  have hcover : (expandingAntiWickCollar (E := E) m)ᶜ ⊆ (spatial ∪ low) ∪ high := by
    intro z hz
    by_cases hx : antiWickMaskRadius m < ‖z.1‖
    · exact Or.inl (Or.inl hx)
    by_cases hlo : ‖z.2‖ < (antiWickMaskRadius m)⁻¹
    · exact Or.inl (Or.inr hlo)
    by_cases hhi : antiWickMaskRadius m < ‖z.2‖
    · exact Or.inr hhi
    exact (hz ⟨le_of_not_gt hx, le_of_not_gt hlo, le_of_not_gt hhi⟩).elim
  have hf : Integrable (fun z => ‖V u z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (V u))).mp (Lp.memLp (V u))
  exact charged_phaseTail_has_component (fun z => ‖V u z‖ ^ 2) hf (fun _ => sq_nonneg _)
    (expandingAntiWickCollar m) spatial low high hs hl hh hcover hcharge

end NavierStokes
