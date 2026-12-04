import PeriodicAffineRegularUniformParent

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 3000000 in
/-- A finite family of moving physical source tests has one L² bound on
    every subinterval of a fixed compact physical-time window. -/
theorem exists_affineMoving_uniform_sourceNorm
    {ι : Type*} {I : Set ℝ} {a b origin M : ℝ}
    (scale : ℝˣ) (S : Finset WaveVector)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hc : ContinuousOn center I) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) I)
    (hclock : MapsTo (normalizedTime scale origin) (Icc a b) I)
    (labels : Finset ι) (Ψ : ι → ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsupport : ∀ i ∈ labels, ∀ t ∈ I, tsupport (Ψ i t) ⊆ K)
    (hΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => Ψ i z.1 z.2) (I ×ˢ (univ : Set Space)))
    (hDΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ i z.1) z.2)
      (I ×ˢ (univ : Set Space))) :
    ∃ bound > (0 : ℝ), ∀ i ∈ labels, ∀ {a' b' : ℝ}, a ≤ a' → a' < b' → b' ≤ b →
      let g := fun t => (((scale : ℝ) : ℂ) ^ 2) •
        affineMovingResidualPhysicalTest scale origin M S center e (Ψ i) t
      ∀ hg : MemLp g 2 (ownershipTimeMeasure a' b'), ‖hg.toLp g‖ ≤ bound := by
  classical
  let g (i : ι) (t : ℝ) := (((scale : ℝ) : ℂ) ^ 2) •
    affineMovingResidualPhysicalTest scale origin M S center e (Ψ i) t
  have hbounded (i : ι) (hi : i ∈ labels) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ‖g i t‖ ≤ C := by
    have hg : ContinuousOn (g i) (Icc a b) :=
      (continuousOn_affineMovingResidualPhysicalTest scale origin M S center e hc he hclock (Ψ i) K hK
        (hΨsupport i hi) (hΨ i hi) (hDΨ i hi)).const_smul _
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    exact ⟨max 0 C, le_max_left _ _, fun t ht => (hC t ht).trans (le_max_right _ _)⟩
  let C (i : ι) := if hi : i ∈ labels then Classical.choose (hbounded i hi) else 0
  have hC (i : ι) (hi : i ∈ labels) : 0 ≤ C i ∧ ∀ t ∈ Icc a b, ‖g i t‖ ≤ C i := by
    simpa only [C, dif_pos hi] using Classical.choose_spec (hbounded i hi)
  let D := ∑ i ∈ labels, C i
  have hD : 0 ≤ D := Finset.sum_nonneg fun i hi => (hC i hi).1
  have hD' (i : ι) (hi : i ∈ labels) (t : ℝ) (ht : t ∈ Icc a b) : ‖g i t‖ ≤ D :=
    ((hC i hi).2 t ht).trans (Finset.single_le_sum (fun j hj => (hC j hj).1) hi)
  let bound := D * Real.sqrt (max 1 (b - a)) + 1
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  refine ⟨bound, hbound, ?_⟩
  intro i hi a' b' haa hab hbb g' hg
  have hae : ∀ᵐ t ∂ownershipTimeMeasure a' b', ‖g' t‖ ≤ D := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc a' b') from measurableSet_Ioc)] with t ht
    exact hD' i hi t ⟨haa.trans ht.1.le, ht.2.trans hbb⟩
  have hlen : b' - a' ≤ max 1 (b - a) := (by linarith : b' - a' ≤ b - a).trans (le_max_right _ _)
  calc
    ‖hg.toLp g'‖ ≤ D * Real.sqrt (b' - a') := norm_toLp_annularSource_le hab hD hg hae
    _ ≤ D * Real.sqrt (max 1 (b - a)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlen) hD
    _ ≤ bound := by dsimp only [bound]; linarith

end NavierStokes
