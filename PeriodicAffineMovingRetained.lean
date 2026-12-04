import PeriodicAffineMovingCutoff

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 1500000 in
/-- A fixed finite family of moving affine tests has zero-free retained
    Fourier crossings that certify the corresponding true source work. -/
theorem SolvesOn.exists_affineMovingLow_retained_crossings
    {ι : Type*} {T ν origin M r s b δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hM : 1 ≤ M) (hrs : r ≤ s) (hb : b < T) (hδ : 0 < δ) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Icc 0 b))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc r s))
    (labels : Finset ι) (Ψ : ι → ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsmooth : ∀ i ∈ labels, ∀ t ∈ Icc r s, ContDiff ℝ 1 (Ψ i t))
    (hΨsupport : ∀ i ∈ labels, ∀ t ∈ Icc r s, tsupport (Ψ i t) ⊆ K)
    (hΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => Ψ i z.1 z.2) ((Icc r s) ×ˢ (univ : Set Space)))
    (hDΨ : ∀ i ∈ labels, ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ i z.1) z.2)
      ((Icc r s) ×ˢ (univ : Set Space)))
    (lower upper : ι → ℝ) (hgap : ∀ i ∈ labels, lower i + δ < upper i - δ) :
    let f (i : ι) (q : ℝ) := |∫ t in r..q, parabolicAffineMovingLowSourceTrace scale origin M u center e (Ψ i) t|
    ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧ ∃ records : Finset (ι × ℝ),
      let g (i : ι) (q : ℝ) := |∫ t in r..q, parabolicAffineMovingLowFourierTrace S scale origin M u center e (Ψ i) t|
      (∀ i q, (i, q) ∈ records ↔ i ∈ labels ∧ LowerResetUpperHit (g i) r s (lower i + δ) (upper i - δ) q) ∧
      ∀ i ∈ labels, ∀ a t : ℝ, a ∈ Icc r t → t ≤ s →
        f i a ≤ lower i → upper i < f i t →
        ∃ q ∈ Ioo a t, (i, q) ∈ records ∧ upper i - 2 * δ ≤ f i q := by
  intro f
  obtain ⟨S, hS, herror⟩ := hu.exists_affineMovingLow_uniform_zeroFree_cutoff hν hmean hM hrs hb hδ
    scale center e hclock hchart labels Ψ K hK hΨsmooth hΨsupport hΨ hDΨ
  have hclock' : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T) := fun t ht =>
    ⟨(hclock ht).1, (hclock ht).2.trans_lt hb⟩
  have hc : ContinuousOn center (Icc r s) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  let g (i : ι) (q : ℝ) := |∫ t in r..q, parabolicAffineMovingLowFourierTrace S scale origin M u center e (Ψ i) t|
  have hcont (i : ι) (hi : i ∈ labels) : ContinuousOn (g i) (Icc r s) := by
    have h := hu.continuousOn_parabolicAffineMovingLowFourierTrace hν.le hM hrs S scale center e hclock' hc he
      (Ψ i) K hK (hΨsupport i hi) (hΨ i hi) (hDΨ i hi)
    have hint := h.intervalIntegrable_of_Icc (μ := volume) hrs
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc : r ∈ uIcc r s)
    simpa only [g, uIcc_of_le hrs] using hprim.abs
  have herr (i : ι) (hi : i ∈ labels) (q : ℝ) (hq : q ∈ Icc r s) : |g i q - f i q| ≤ δ := by
    rw [abs_sub_comm]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (herror i hi q hq)
  obtain ⟨records, hrecords, hcross⟩ := exists_retained_crossing_records labels f g lower upper hcont hgap herr
  exact ⟨S, hS, records, hrecords, hcross⟩

end NavierStokes
