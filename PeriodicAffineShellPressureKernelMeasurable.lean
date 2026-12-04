import PeriodicAffineShellPressureKernel
import MeasurablePeriodicSourceTest

open MeasureTheory Set

namespace NavierStokes

/-- A jointly measurable pressure profile and continuous chart give
    measurable coefficients for every pressure-shell source test. -/
theorem measurable_affineShellPressureKernel
    (scale : ℝ) (e : ℝ → Space ≃L[ℝ] Space)
    (he : Continuous (fun t => (e t).toContinuousLinearMap))
    (center : ℝ → Space) (hcenter : Continuous center)
    (F : ℝ × Space → ℂ) (hF : Measurable F) (z : PeriodicSourceIndex) :
    Measurable (fun t => affineShellPressureKernel scale (e t) (center t) (fun x => F (t, x)) z) := by
  let k := z.1.1 + z.2.1
  let a : ℂ := ((scale⁻¹ ^ 2 : ℝ) : ℂ) * periodicPressureMultiplier k z.2.2 z.1.2
  let B (t : ℝ) : Space →L[ℝ] Space := scale⁻¹ • (e t).toContinuousLinearMap
  have hB : Continuous B := he.const_smul _
  have hpos : Continuous (fun p : ℝ × Space => B p.1 p.2 + center p.1) :=
    ((hB.comp continuous_fst).clm_apply continuous_snd).add (hcenter.comp continuous_fst)
  let f (t : ℝ) (x : Space) : ℂ := F (t, x) * modeCharacter k (B t x + center t)
  have hf : StronglyMeasurable (Function.uncurry f) :=
    (hF.mul ((smooth_modeCharacter k).continuous.comp hpos).measurable).stronglyMeasurable
  have hI : StronglyMeasurable (fun t => ∫ x, f t x) := hf.integral_prod_right
  change Measurable (fun t => a * ∫ x, f t x)
  exact measurable_const.mul hI.measurable

/-- The moving pressure-shell test is strongly measurable up to null sets
    in the normalized source space. -/
theorem aestronglyMeasurable_affineShellPressureTest
    {μ : Measure ℝ} (scale : ℝ) (e : ℝ → Space ≃L[ℝ] Space)
    (he : Continuous (fun t => (e t).toContinuousLinearMap))
    (center : ℝ → Space) (hcenter : Continuous center)
    (F : ℝ × Space → ℂ) (hF : Measurable F)
    (hk : ∀ t, Summable (periodicSourceKernelWeight
      (affineShellPressureKernel scale (e t) (center t) (fun x => F (t, x))))) :
    AEStronglyMeasurable (fun t => periodicSourceTest zero_lt_one
      (affineShellPressureKernel scale (e t) (center t) (fun x => F (t, x))) (hk t)) μ :=
  aestronglyMeasurable_periodicSourceTest_of_kernel _ hk
    (fun z => (measurable_affineShellPressureKernel scale e he center hcenter F hF z).aestronglyMeasurable)

end NavierStokes
