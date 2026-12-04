import PeriodicAffineHighKernelTimeMeasurable
import PeriodicAffineHighSourceTimeMemLp

open Filter MeasureTheory Set

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- The full finite moving high-input bundle remains measurable after
    passage to physical time. -/
theorem aestronglyMeasurable_physicalTime_affineHighKernelBundle
    {μ : Measure ℝ} (scale origin : ℝ)
    (e : ℝ → Space ≃L[ℝ] Space)
    (he : Continuous (fun t => (e t).toContinuousLinearMap))
    (hei : Continuous (fun t => (e t).symm.toContinuousLinearMap))
    (center : ℝ → Space) (hc : Continuous center)
    (G : ℝ × Space → Space) (hG : Continuous G)
    (S : Set WaveVector) (I : Finset (Fin 3 × Fin 3))
    (hk : ∀ t j i, Summable (periodicSourceKernelWeight
      (affineHighDerivativeKernel scale (e t) (center t) (fun x => G (t, x)) S j i))) :
    AEStronglyMeasurable (fun q => ((scale : ℂ) ^ 2) •
      ∑ k ∈ I, periodicSourceTest zero_lt_one
        (affineHighDerivativeKernel scale (e (normalizedTime scale origin q))
          (center (normalizedTime scale origin q))
          (fun x => G (normalizedTime scale origin q, x)) S k.1 k.2)
        (hk (normalizedTime scale origin q) k.1 k.2)) μ := by
  classical
  let τ (q : ℝ) := normalizedTime scale origin q
  have hτ : Continuous τ := by
    dsimp [τ, normalizedTime]
    fun_prop
  let e' (q : ℝ) := e (τ q)
  let c' (q : ℝ) := center (τ q)
  let G' (p : ℝ × Space) := G (τ p.1, p.2)
  have he' : Continuous (fun q => (e' q).toContinuousLinearMap) := he.comp hτ
  have hei' : Continuous (fun q => (e' q).symm.toContinuousLinearMap) := hei.comp hτ
  have hc' : Continuous c' := hc.comp hτ
  have hG' : Continuous G' := hG.comp ((hτ.comp continuous_fst).prodMk continuous_snd)
  have hcomp (k : Fin 3 × Fin 3) : AEStronglyMeasurable
      (fun q => periodicSourceTest zero_lt_one
        (affineHighDerivativeKernel scale (e' q) (c' q) (fun x => G' (q, x)) S k.1 k.2)
        (hk (τ q) k.1 k.2)) μ :=
    aestronglyMeasurable_affineHighDerivativeTest_of_continuous scale e' he' hei' c' hc' G' hG' S k.1 k.2
      (fun q => hk (τ q) k.1 k.2)
  have hsum := Finset.aestronglyMeasurable_sum I (fun k _ => hcomp k)
  have hcst : AEStronglyMeasurable (fun _ : ℝ => (scale : ℂ) ^ 2) μ := aestronglyMeasurable_const
  have hscaled := hcst.smul hsum
  simpa only [Finset.sum_apply, e', c', G', τ] using hscaled

end NavierStokes
