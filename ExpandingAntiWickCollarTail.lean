import AntiWickCollarPlateau
import AntiWickMaskDefectTail

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

/-- The phase-space collar where the expanding mask is identically one. -/
def expandingAntiWickCollar {E : Type*} [NormedAddCommGroup E] (m : ℕ) : Set (E × E) :=
  {z | ‖z.1‖ ≤ antiWickMaskRadius m ∧
    (antiWickMaskRadius m)⁻¹ ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ antiWickMaskRadius m}

theorem isClosed_expandingAntiWickCollar {E : Type*} [NormedAddCommGroup E] (m : ℕ) :
    IsClosed (expandingAntiWickCollar (E := E) m) := by
  exact (isClosed_le continuous_fst.norm continuous_const).inter
    ((isClosed_le continuous_const continuous_snd.norm).inter (isClosed_le continuous_snd.norm continuous_const))

/-- The expanding-mask defect is bounded by phase-space mass outside the
    explicit position ball and frequency annulus. -/
theorem expandingAntiWickMask_defect_le_collarTail
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure (E × E)} (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (m : ℕ) (u : H) :
    (∫ z, (1 - expandingAntiWickMask m z) ^ 2 * ‖V u z‖ ^ 2 ∂μ) ≤
      ∫ z in (expandingAntiWickCollar (E := E) m)ᶜ, ‖V u z‖ ^ 2 ∂μ := by
  apply antiWick_maskDefect_le_phaseTail V (measurable_expandingAntiWickMask m)
  · intro z
    have h := expandingAntiWickMask_mem_Icc m z
    rw [abs_of_nonneg h.1]
    exact h.2
  · intro z
    exact (expandingAntiWickMask_mem_Icc m z).1
  · exact (isClosed_expandingAntiWickCollar m).measurableSet
  · intro z hz
    exact expandingAntiWickMask_eq_one_of_collar m z hz.1 hz.2.1 hz.2.2

end NavierStokes
