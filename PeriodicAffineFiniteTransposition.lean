import PeriodicAffineSourceRegistry

open MeasureTheory Set

namespace NavierStokes

/-- A compact affine source test can be truncated to a finite Fourier
    list with the exact tail bound supplied by the physical velocity. -/
theorem SolvesOn.abs_affineLowSourceTrace_sub_fourierTrace_le
    {T ν origin M t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (S : Finset WaveVector) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : Space → Space)
    (ht : physicalTime scale origin t ∈ Ico 0 T)
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    let w (x : Space) := u (x, physicalTime scale origin t)
    let U := periodicLowFrequencyVelocity M w
    let Φ := parabolicAffineLowReceiver scale (e t) U (center t) Ψ
    |parabolicAffineLowSourceTrace scale origin M u center e Ψ t -
      parabolicAffineLowFourierTrace S scale origin M u center e Ψ t| ≤
        (3 * ∫ y, ‖Φ y‖) * ∑' k : {k // k ∉ S}, ‖velocityFourierCoeff w k‖ := by
  intro w U Φ
  have hU : ContDiff ℝ 1 U := (smooth_periodicLowFrequencyVelocity M w).of_le (by simp)
  have hdiv : ∀ z, spatialDivergence U z = 0 := hu.periodicLowFrequencyVelocity_divergence_zero ht
  simpa only [parabolicAffineLowSourceTrace, parabolicAffineLowFourierTrace, w, U, Φ] using
    (abs_parabolicAffineLowSource_sub_fourierSum_le scale (e t) (hu.smoothPeriodicSolenoidal_slice ht)
      hU hdiv hΨ hΨc (center t) S)

set_option maxHeartbeats 1800000 in
/-- For a finite family of fixed compact affine tests, one finite Fourier
    list approximates all their running works uniformly on the window. -/
theorem SolvesOn.exists_affineLow_uniform_running_fourier_cutoff
    {ι : Type*} {T ν origin M r s b δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hrs : r ≤ s) (hb : b < T) (hδ : 0 < δ) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Icc 0 b))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc r s))
    (labels : Finset ι) (Ψ : ι → Space → Space)
    (hΨ : ∀ i ∈ labels, ContDiff ℝ 1 (Ψ i)) (hΨc : ∀ i ∈ labels, HasCompactSupport (Ψ i)) :
    ∃ S : Finset WaveVector, ∀ i ∈ labels, ∀ q ∈ Icc r s,
      |(∫ t in r..q, parabolicAffineLowSourceTrace scale origin M u center e (Ψ i) t) -
        (∫ t in r..q, parabolicAffineLowFourierTrace S scale origin M u center e (Ψ i) t)| ≤ δ := by
  classical
  have hclock' : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T) := fun t ht =>
    ⟨(hclock ht).1, (hclock ht).2.trans_lt hb⟩
  have hc : ContinuousOn center (Icc r s) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t))
  let Φ (i : ι) (t : ℝ) := parabolicAffineLowReceiver scale (e t) (U t) (center t) (Ψ i)
  have hbound (i : ι) (hi : i ∈ labels) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc r s, (∫ y, ‖Φ i t y‖) ≤ D := by
    have hΦ : ContinuousOn (fun z : ℝ × Space => Φ i z.1 z.2) ((Icc r s) ×ˢ (univ : Set Space)) :=
      hu.continuousOn_parabolicAffineLowReceiver_uncurry hν hM hrs scale center e hclock' hc he (hΨ i hi)
    have hzero (t : ℝ) (y : Space) (_ : t ∈ Icc r s) (hy : y ∉ tsupport (Ψ i)) : ‖Φ i t y‖ = 0 := by
      have hz : parabolicAffineLowAdjoint (scale : ℝ) (e t) (U t) (center t) (Ψ i) y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hy
          (tsupport_parabolicAffineLowAdjoint_subset (scale : ℝ) (e t) (U t) (center t) (Ψ i) h))
      simp [Φ, parabolicAffineLowReceiver, hz]
    have hcont : ContinuousOn (fun t => ∫ y, ‖Φ i t y‖) (Icc r s) :=
      continuousOn_integral_of_compact_support (hΨc i hi) hΦ.norm hzero
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max 0 D, le_max_left _ _, ?_⟩
    intro t ht
    have hnorm : |∫ y, ‖Φ i t y‖| ≤ D := by simpa only [Real.norm_eq_abs] using hD t ht
    exact (le_abs_self _).trans (hnorm.trans (le_max_right _ _))
  let D (i : ι) : ℝ := if hi : i ∈ labels then Classical.choose (hbound i hi) else 0
  have hD (i : ι) (hi : i ∈ labels) : 0 ≤ D i ∧ ∀ t ∈ Icc r s, (∫ y, ‖Φ i t y‖) ≤ D i := by
    simpa only [D, dif_pos hi] using Classical.choose_spec (hbound i hi)
  let C := ∑ i ∈ labels, D i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i hi => (hD i hi).1
  have hDi (i : ι) (hi : i ∈ labels) (t : ℝ) (ht : t ∈ Icc r s) : (∫ y, ‖Φ i t y‖) ≤ C :=
    ((hD i hi).2 t ht).trans (Finset.single_le_sum (fun j hj => (hD j hj).1) hi)
  let η := δ / (1 + 3 * C * (s - r))
  have hlen : 0 ≤ s - r := sub_nonneg.mpr hrs
  have hden : 0 < 1 + 3 * C * (s - r) := by positivity
  have hη : 0 < η := div_pos hδ hden
  obtain ⟨S, htail⟩ := hu.exists_small_weighted_tail_on_prefix hb 0 hη
  refine ⟨S, ?_⟩
  intro i hi q hq
  let f := parabolicAffineLowSourceTrace scale origin M u center e (Ψ i)
  let g := parabolicAffineLowFourierTrace S scale origin M u center e (Ψ i)
  have hf : ContinuousOn f (Icc r s) :=
    hu.continuousOn_parabolicAffineLowSourceTrace hν hM hrs scale center e hclock' hc he (hΨ i hi) (hΨc i hi)
  have hg : ContinuousOn g (Icc r s) :=
    hu.continuousOn_parabolicAffineLowFourierTrace hν hM hrs S scale center e hclock' hc he (hΨ i hi) (hΨc i hi)
  have hsub : Icc r q ⊆ Icc r s := Icc_subset_Icc_right hq.2
  have hfi : IntervalIntegrable f volume r q := (hf.mono hsub).intervalIntegrable_of_Icc hq.1
  have hgi : IntervalIntegrable g volume r q := (hg.mono hsub).intervalIntegrable_of_Icc hq.1
  have hpoint (t : ℝ) (ht : t ∈ Icc r q) : ‖f t - g t‖ ≤ 3 * C * η := by
    have ht' := hsub ht
    have hphysical := hclock ht'
    have htail' : (∑' k : {k // k ∉ S}, ‖velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) k‖) < η := by
      simpa only [waveWeight, pow_zero, one_mul] using htail (physicalTime scale origin t) hphysical
    have h := hu.abs_affineLowSourceTrace_sub_fourierTrace_le (M := M) S scale center e (Ψ i) (hclock' ht') (hΨ i hi) (hΨc i hi)
    rw [Real.norm_eq_abs]
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hDi i hi t ht') (by norm_num)) htail'.le
      (tsum_nonneg fun _ => norm_nonneg _) (by positivity))
  change |(∫ t in r..q, f t) - (∫ t in r..q, g t)| ≤ δ
  rw [← intervalIntegral.integral_sub hfi hgi, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t in r..q, ‖f t - g t‖ := intervalIntegral.norm_integral_le_integral_norm hq.1
    _ ≤ ∫ _t in r..q, 3 * C * η :=
      intervalIntegral.integral_mono_on hq.1 (hfi.sub hgi).norm (intervalIntegrable_const) hpoint
    _ = (q - r) * (3 * C * η) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (s - r) * (3 * C * η) := mul_le_mul_of_nonneg_right (sub_le_sub_right hq.2 r) (by positivity)
    _ ≤ (1 + 3 * C * (s - r)) * η := by nlinarith [hη.le]
    _ = δ := by dsimp only [η]; field_simp

end NavierStokes
