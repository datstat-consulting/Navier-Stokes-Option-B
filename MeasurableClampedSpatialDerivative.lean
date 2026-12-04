import Mathlib.Analysis.Calculus.FDeriv.Measurable
import AffineOneForm

open MeasureTheory Set

namespace NavierStokes

/-- A continuous trajectory on a closed interval admits a globally
    measurable spatial derivative after clamping the time parameter. -/
theorem measurable_fderiv_clamped_trajectory
    {a b : ℝ} (hab : a ≤ b) (G : ℝ × Space → Space)
    (hG : ContinuousOn G (Icc a b ×ˢ univ)) :
    let clamp (t : ℝ) := max a (min b t)
    Measurable (fun z : ℝ × Space => fderiv ℝ (fun x => G (clamp z.1, x)) z.2) ∧
      ∀ t ∈ Icc a b, ∀ x : Space,
        fderiv ℝ (fun y => G (clamp t, y)) x = fderiv ℝ (fun y => G (t, y)) x := by
  intro clamp
  have hclamp : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hmem (t : ℝ) : clamp t ∈ Icc a b := by
    constructor
    · exact le_max_left _ _
    · exact max_le hab (min_le_left _ _)
  let f (t : ℝ) (x : Space) := G (clamp t, x)
  have hf : Continuous (Function.uncurry f) := by
    apply continuousOn_univ.mp
    exact hG.comp ((hclamp.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨hmem z.1, mem_univ _⟩)
  refine ⟨measurable_fderiv_with_param ℝ hf, ?_⟩
  intro t ht x
  have hclip : clamp t = t := by
    dsimp only [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  rw [hclip]

end NavierStokes
