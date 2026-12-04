import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

open MeasureTheory Set

namespace NavierStokes

/-- The affine time change carries Lebesgue-null sets on the child
    interval back to null sets on the root interval. -/
theorem quasiMeasurePreserving_parabolicTime_on_Icc
    {q : ℝ} (hq : 0 < q) (origin a b : ℝ) :
    Measure.QuasiMeasurePreserving (fun t : ℝ => q ^ 2 * (t - origin))
      ((volume : Measure ℝ).restrict (Icc a b))
      ((volume : Measure ℝ).restrict (Icc (q ^ 2 * (a - origin)) (q ^ 2 * (b - origin)))) := by
  have hdilation : Measure.QuasiMeasurePreserving (fun t : ℝ => q ^ 2 * t) volume volume :=
    (volume : Measure ℝ).quasiMeasurePreserving_smul (pow_ne_zero 2 hq.ne')
  have htranslation := (measurePreserving_sub_right (volume : Measure ℝ) origin).quasiMeasurePreserving
  refine (hdilation.comp htranslation).restrict ?_
  intro t ht
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right ht.1 origin) (sq_nonneg q),
    mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 origin) (sq_nonneg q)⟩

/-- An a.e. strongly measurable child path stays a.e. strongly
    measurable when read on the root clock and root interval. -/
theorem aestronglyMeasurable_parabolicTime_on_Icc
    {H : Type*} [TopologicalSpace H] {child : ℝ → H}
    {q : ℝ} (hq : 0 < q) (origin a b : ℝ)
    (hchild : AEStronglyMeasurable child
      ((volume : Measure ℝ).restrict (Icc (q ^ 2 * (a - origin)) (q ^ 2 * (b - origin))))) :
    AEStronglyMeasurable (fun t => child (q ^ 2 * (t - origin)))
      ((volume : Measure ℝ).restrict (Icc a b)) :=
  hchild.comp_quasiMeasurePreserving (quasiMeasurePreserving_parabolicTime_on_Icc hq origin a b)

end NavierStokes
