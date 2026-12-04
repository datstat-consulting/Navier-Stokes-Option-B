import Mathlib.Analysis.Calculus.FDeriv.Measurable
import PeriodicAffineHighDerivativeKernel
import MeasurablePeriodicSourceTest

open Filter MeasureTheory Set

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- Joint continuity of a moving chart test and frame makes every affine
    high-kernel coefficient measurable in time. -/
theorem measurable_affineHighDerivativeKernel_of_continuous
    (scale : ℝ) (e : ℝ → Space ≃L[ℝ] Space)
    (he : Continuous (fun t => (e t).toContinuousLinearMap))
    (hei : Continuous (fun t => (e t).symm.toContinuousLinearMap))
    (center : ℝ → Space) (hc : Continuous center)
    (G : ℝ × Space → Space) (hG : Continuous G)
    (S : Set WaveVector) (j i : Fin 3) (z : PeriodicSourceIndex) :
    Measurable (fun t => affineHighDerivativeKernel scale (e t) (center t) (fun x => G (t, x)) S j i z) := by
  classical
  by_cases hz : z.1.1 ∈ S ∧ z.1.2 = j ∧ z.2.2 = i
  · have huncurry : Continuous (Function.uncurry (fun t x => G (t, x))) := by
      have heq : Function.uncurry (fun t x => G (t, x)) = G := by
        funext p
        cases p
        rfl
      rw [heq]
      exact hG
    have hD : Measurable (fun p : ℝ × Space => fderiv ℝ (fun x => G (p.1, x)) p.2) :=
      measurable_fderiv_with_param ℝ huncurry
    have hv : Continuous (fun p : ℝ × Space => scale⁻¹ • (e p.1).symm (basis j)) :=
      ((hei.comp continuous_fst).clm_apply continuous_const).const_smul _
    have hB : Continuous (fun p : ℝ × Space => scale⁻¹ • (e p.1).toContinuousLinearMap) :=
      (he.comp continuous_fst).const_smul _
    have hw : Continuous (fun p : ℝ × Space =>
        spatialTranspose (scale⁻¹ • (e p.1).toContinuousLinearMap) (basis i)) :=
      (spatialTranspose.continuous.comp hB).clm_apply continuous_const
    have happly : Continuous (fun p : (Space →L[ℝ] Space) × Space => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hDv : Measurable (fun p : ℝ × Space =>
        fderiv ℝ (fun x => G (p.1, x)) p.2 (scale⁻¹ • (e p.1).symm (basis j))) :=
      happly.measurable.comp (hD.prodMk hv.measurable)
    have hdot : Measurable (fun p : ℝ × Space => dotVelocity
        (fderiv ℝ (fun x => G (p.1, x)) p.2 (scale⁻¹ • (e p.1).symm (basis j)))
        (spatialTranspose (scale⁻¹ • (e p.1).toContinuousLinearMap) (basis i))) :=
      (continuous_dotVelocity continuous_fst continuous_snd).measurable.comp (hDv.prodMk hw.measurable)
    have hpos : Continuous (fun p : ℝ × Space =>
        (scale⁻¹ • (e p.1).toContinuousLinearMap) p.2 + center p.1) :=
      (hB.clm_apply continuous_snd).add (hc.comp continuous_fst)
    let wave := z.1.1 + z.2.1
    have hphase : Continuous (fun p : ℝ × Space => modeCharacter wave
        ((scale⁻¹ • (e p.1).toContinuousLinearMap) p.2 + center p.1)) :=
      (smooth_modeCharacter wave).continuous.comp hpos
    let f (t : ℝ) (x : Space) : ℂ :=
      (dotVelocity (fderiv ℝ (fun y => G (t, y)) x (scale⁻¹ • (e t).symm (basis j)))
        (spatialTranspose (scale⁻¹ • (e t).toContinuousLinearMap) (basis i)) : ℂ) *
      modeCharacter wave ((scale⁻¹ • (e t).toContinuousLinearMap) x + center t)
    have hf : StronglyMeasurable (Function.uncurry f) :=
      ((Complex.continuous_ofReal.measurable.comp hdot).mul hphase.measurable).stronglyMeasurable
    have hint : StronglyMeasurable (fun t => ∫ x, f t x) := hf.integral_prod_right
    have heq (t : ℝ) : affineHighDerivativeKernel scale (e t) (center t) (fun x => G (t, x)) S j i z =
        ∫ x, f t x := by
      simp only [affineHighDerivativeKernel, Set.indicator_of_mem (show z ∈
        {z : PeriodicSourceIndex | z.1.1 ∈ S ∧ z.1.2 = j ∧ z.2.2 = i} from hz),
        affineScalarFourierTest, affineHighDerivativeProfile, f, wave]
    simpa only [heq] using hint.measurable
  · have heq (t : ℝ) : affineHighDerivativeKernel scale (e t) (center t) (fun x => G (t, x)) S j i z = 0 := by
      simp [affineHighDerivativeKernel, hz]
    simp_rw [heq]
    exact measurable_const

/-- The resulting full source test is almost-everywhere strongly
    measurable for any time measure. -/
theorem aestronglyMeasurable_affineHighDerivativeTest_of_continuous
    {μ : Measure ℝ} (scale : ℝ) (e : ℝ → Space ≃L[ℝ] Space)
    (he : Continuous (fun t => (e t).toContinuousLinearMap))
    (hei : Continuous (fun t => (e t).symm.toContinuousLinearMap))
    (center : ℝ → Space) (hc : Continuous center)
    (G : ℝ × Space → Space) (hG : Continuous G) (S : Set WaveVector) (j i : Fin 3)
    (hk : ∀ t, Summable (periodicSourceKernelWeight
      (affineHighDerivativeKernel scale (e t) (center t) (fun x => G (t, x)) S j i))) :
    AEStronglyMeasurable (fun t => periodicSourceTest zero_lt_one
      (affineHighDerivativeKernel scale (e t) (center t) (fun x => G (t, x)) S j i) (hk t)) μ :=
  aestronglyMeasurable_periodicSourceTest_of_kernel _ hk
    (fun z => (measurable_affineHighDerivativeKernel_of_continuous scale e he hei center hc G hG S j i z).aestronglyMeasurable)

end NavierStokes
