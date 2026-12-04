import PeriodicAffineHighBundleTimeMeasurable

open Filter MeasureTheory Set

namespace NavierStokes

/-- Extend a trajectory by holding its endpoint values outside the
    normalized time interval. -/
noncomputable def affineTimeClamp (a b t : ℝ) : ℝ := max a (min b t)

theorem continuous_affineTimeClamp (a b : ℝ) : Continuous (affineTimeClamp a b) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem affineTimeClamp_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    affineTimeClamp a b t ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem affineTimeClamp_eq {a b t : ℝ} (ht : t ∈ Icc a b) : affineTimeClamp a b t = t := by
  simp only [affineTimeClamp, min_eq_right ht.2, max_eq_right ht.1]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- Continuous frame and test trajectories on a closed interval produce
    a measurable physical-time bundle after endpoint extension. -/
theorem exists_aestronglyMeasurable_clamped_affineHighBundle
    {μ : Measure ℝ} {a b : ℝ} (hab : a ≤ b) (scale origin : ℝ)
    (e : ℝ → Space ≃L[ℝ] Space)
    (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc a b))
    (hei : ContinuousOn (fun t => (e t).symm.toContinuousLinearMap) (Icc a b))
    (center : ℝ → Space) (hc : ContinuousOn center (Icc a b))
    (G : ℝ × Space → Space) (hG : ContinuousOn G (Icc a b ×ˢ univ))
    (S : Set WaveVector) (I : Finset (Fin 3 × Fin 3))
    (hk : ∀ t ∈ Icc a b, ∀ j i, Summable (periodicSourceKernelWeight
      (affineHighDerivativeKernel scale (e t) (center t) (fun x => G (t, x)) S j i))) :
    let clamp := affineTimeClamp a b
    ∃ hk' : ∀ t j i, Summable (periodicSourceKernelWeight
      (affineHighDerivativeKernel scale (e (clamp t)) (center (clamp t))
        (fun x => G (clamp t, x)) S j i)),
      AEStronglyMeasurable (fun q => ((scale : ℂ) ^ 2) •
        ∑ k ∈ I, periodicSourceTest zero_lt_one
          (affineHighDerivativeKernel scale (e (clamp (normalizedTime scale origin q)))
            (center (clamp (normalizedTime scale origin q)))
            (fun x => G (clamp (normalizedTime scale origin q), x)) S k.1 k.2)
          (hk' (normalizedTime scale origin q) k.1 k.2)) μ := by
  intro clamp
  have hclamp : Continuous clamp := continuous_affineTimeClamp a b
  have hmem (t : ℝ) : clamp t ∈ Icc a b := affineTimeClamp_mem hab t
  let e' (t : ℝ) := e (clamp t)
  let c' (t : ℝ) := center (clamp t)
  let G' (p : ℝ × Space) := G (clamp p.1, p.2)
  have he' : Continuous (fun t => (e' t).toContinuousLinearMap) := by
    apply continuousOn_univ.mp
    exact he.comp hclamp.continuousOn (fun t _ => hmem t)
  have hei' : Continuous (fun t => (e' t).symm.toContinuousLinearMap) := by
    apply continuousOn_univ.mp
    exact hei.comp hclamp.continuousOn (fun t _ => hmem t)
  have hc' : Continuous c' := by
    apply continuousOn_univ.mp
    exact hc.comp hclamp.continuousOn (fun t _ => hmem t)
  have hG' : Continuous G' := by
    apply continuousOn_univ.mp
    exact hG.comp ((hclamp.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p _ => ⟨hmem p.1, mem_univ _⟩)
  let hk' (t : ℝ) (j i : Fin 3) := hk (clamp t) (hmem t) j i
  refine ⟨hk', ?_⟩
  exact aestronglyMeasurable_physicalTime_affineHighKernelBundle scale origin e' he' hei' c' hc' G' hG' S I hk'

end NavierStokes
