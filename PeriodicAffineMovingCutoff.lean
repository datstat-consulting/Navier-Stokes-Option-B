import PeriodicAffineMovingFourier
import PeriodicAffineZeroMode

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 2000000 in
/-- One zero-free Fourier list approximates every running work in a fixed
    finite family of moving affine tests on the regular window. -/
theorem SolvesOn.exists_affineMovingLow_uniform_zeroFree_cutoff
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
      ((Icc r s) ×ˢ (univ : Set Space))) :
    ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧ ∀ i ∈ labels, ∀ q ∈ Icc r s,
      |(∫ t in r..q, parabolicAffineMovingLowSourceTrace scale origin M u center e (Ψ i) t) -
        (∫ t in r..q, parabolicAffineMovingLowFourierTrace S scale origin M u center e (Ψ i) t)| ≤ δ := by
  classical
  have hclock' : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T) := fun t ht =>
    ⟨(hclock ht).1, (hclock ht).2.trans_lt hb⟩
  have hc : ContinuousOn center (Icc r s) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t))
  let Φ (i : ι) (t : ℝ) := parabolicAffineLowReceiver scale (e t) (U t) (center t) (Ψ i t)
  have hbound (i : ι) (hi : i ∈ labels) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc r s, (∫ y, ‖Φ i t y‖) ≤ D := by
    have hΦ : ContinuousOn (fun z : ℝ × Space => Φ i z.1 z.2) ((Icc r s) ×ˢ (univ : Set Space)) :=
      hu.continuousOn_parabolicAffineMovingReceiver hν.le hM hrs scale center e hclock' hc he (Ψ i) (hΨ i hi) (hDΨ i hi)
    have hzero (t : ℝ) (y : Space) (ht : t ∈ Icc r s) (hy : y ∉ K) : ‖Φ i t y‖ = 0 := by
      have hy' : y ∉ tsupport (Ψ i t) := fun h => hy (hΨsupport i hi t ht h)
      have hz : parabolicAffineLowAdjoint (scale : ℝ) (e t) (U t) (center t) (Ψ i t) y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hy'
          (tsupport_parabolicAffineLowAdjoint_subset (scale : ℝ) (e t) (U t) (center t) (Ψ i t) h))
      simp [Φ, parabolicAffineLowReceiver, hz]
    have hcont : ContinuousOn (fun t => ∫ y, ‖Φ i t y‖) (Icc r s) :=
      continuousOn_integral_of_compact_support hK hΦ.norm hzero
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
  obtain ⟨S₀, htail⟩ := hu.exists_small_weighted_tail_on_prefix hb 0 hη
  let S := S₀.erase 0
  refine ⟨S, Finset.notMem_erase _ _, ?_⟩
  intro i hi q hq
  let f := parabolicAffineMovingLowSourceTrace scale origin M u center e (Ψ i)
  let g := parabolicAffineMovingLowFourierTrace S₀ scale origin M u center e (Ψ i)
  have hf : ContinuousOn f (Icc r s) :=
    hu.continuousOn_parabolicAffineMovingLowSourceTrace hν.le hM hrs scale center e hclock' hc he
      (Ψ i) K hK (hΨsmooth i hi) (hΨsupport i hi) (hΨ i hi) (hDΨ i hi)
  have hg : ContinuousOn g (Icc r s) :=
    hu.continuousOn_parabolicAffineMovingLowFourierTrace hν.le hM hrs S₀ scale center e hclock' hc he
      (Ψ i) K hK (hΨsupport i hi) (hΨ i hi) (hDΨ i hi)
  have hsub : Icc r q ⊆ Icc r s := Icc_subset_Icc_right hq.2
  have hfi : IntervalIntegrable f volume r q := (hf.mono hsub).intervalIntegrable_of_Icc hq.1
  have hgi : IntervalIntegrable g volume r q := (hg.mono hsub).intervalIntegrable_of_Icc hq.1
  have hpoint (t : ℝ) (ht : t ∈ Icc r q) : ‖f t - g t‖ ≤ 3 * C * η := by
    have ht' := hsub ht
    have hphysical := hclock ht'
    have htail' : (∑' k : {k // k ∉ S₀}, ‖velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) k‖) < η := by
      simpa only [waveWeight, pow_zero, one_mul] using htail (physicalTime scale origin t) hphysical
    have hΨc : HasCompactSupport (Ψ i t) := hK.of_isClosed_subset (isClosed_tsupport _) (hΨsupport i hi t ht')
    have h := hu.abs_affineLowSourceTrace_sub_fourierTrace_le (M := M) S₀ scale center e (Ψ i t)
      (hclock' ht') (hΨsmooth i hi t ht') hΨc
    rw [Real.norm_eq_abs]
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hDi i hi t ht') (by norm_num)) htail'.le
      (tsum_nonneg fun _ => norm_nonneg _) (by positivity))
  have htruncate : |(∫ t in r..q, f t) - (∫ t in r..q, g t)| ≤ δ := by
    rw [← intervalIntegral.integral_sub hfi hgi, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ t in r..q, ‖f t - g t‖ := intervalIntegral.norm_integral_le_integral_norm hq.1
      _ ≤ ∫ _t in r..q, 3 * C * η :=
        intervalIntegral.integral_mono_on hq.1 (hfi.sub hgi).norm (intervalIntegrable_const) hpoint
      _ = (q - r) * (3 * C * η) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (s - r) * (3 * C * η) := mul_le_mul_of_nonneg_right (sub_le_sub_right hq.2 r) (by positivity)
      _ ≤ (1 + 3 * C * (s - r)) * η := by nlinarith [hη.le]
      _ = δ := by dsimp only [η]; field_simp
  have heq : (∫ t in r..q, parabolicAffineMovingLowFourierTrace S scale origin M u center e (Ψ i) t) =
      ∫ t in r..q, g t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hq.1] at ht
    have ht' := hsub ht
    exact hu.affineLowFourierTrace_erase_zero hν hmean S₀ scale center e (Ψ i t) (hclock' ht')
  rw [heq]
  exact htruncate

end NavierStokes
