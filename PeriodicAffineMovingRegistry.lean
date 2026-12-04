import PeriodicAffineTimeTest

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 1000000 in
/-- A fixed finite family of moving affine tests has a finite registry of
    first upper crossings after lower resets. -/
theorem SolvesOn.exists_affineMovingLowSource_crossing_records
    {ι : Type*} {T ν origin M r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc r s))
    (labels : Finset ι) (Ψ : ι → ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsmooth : ∀ i ∈ labels, ∀ t ∈ Icc r s, ContDiff ℝ 1 (Ψ i t))
    (hΨsupport : ∀ i ∈ labels, ∀ t ∈ Icc r s, tsupport (Ψ i t) ⊆ K)
    (hΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => Ψ i z.1 z.2) ((Icc r s) ×ˢ (univ : Set Space)))
    (hDΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ i z.1) z.2)
      ((Icc r s) ×ˢ (univ : Set Space)))
    (lower upper : ι → ℝ) (hgap : ∀ i ∈ labels, lower i < upper i) :
    let work (i : ι) (q : ℝ) := |∫ t in r..q, parabolicAffineMovingLowSourceTrace scale origin M u center e (Ψ i) t|
    ∃ records : Finset (ι × ℝ),
      (∀ i q, (i, q) ∈ records ↔ i ∈ labels ∧ LowerResetUpperHit (work i) r s (lower i) (upper i) q) ∧
      ∀ i ∈ labels, ∀ a t : ℝ, a ∈ Icc r t → t ≤ s →
        work i a ≤ lower i → upper i < work i t → ∃ q ∈ Ioo a t, (i, q) ∈ records := by
  classical
  intro work
  have hc : ContinuousOn center (Icc r s) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  have hcont (i : ι) (hi : i ∈ labels) : ContinuousOn (work i) (Icc r s) := by
    have h := hu.continuousOn_parabolicAffineMovingLowSourceTrace hν hM hrs scale center e hclock hc he
      (Ψ i) K hK (hΨsmooth i hi) (hΨsupport i hi) (hΨ i hi) (hDΨ i hi)
    have hint := h.intervalIntegrable_of_Icc (μ := volume) hrs
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc : r ∈ uIcc r s)
    simpa only [work, uIcc_of_le hrs] using hprim.abs
  let F := finite_lowerResetUpperHit_records labels work lower upper hcont hgap
  refine ⟨F.toFinset, fun i q => F.mem_toFinset, ?_⟩
  intro i hi a t ha ht hlo hhi
  have hsub : Icc a t ⊆ Icc r s := Icc_subset_Icc ha.1 ht
  obtain ⟨q, hq, hval, hearly⟩ := exists_first_crossing ha.2 ((hcont i hi).mono hsub)
    (hlo.trans_lt (hgap i hi)) hhi.le
  have hqt : q < t := lt_of_le_of_ne hq.2 (fun h => hhi.ne (h ▸ hval.symm))
  refine ⟨q, ⟨hq.1, hqt⟩, F.mem_toFinset.mpr ?_⟩
  exact ⟨hi, ⟨ha.1.trans hq.1.le, hq.2.trans ht⟩, hval, a, ⟨ha.1, hq.1⟩, hlo, hearly⟩

end NavierStokes
