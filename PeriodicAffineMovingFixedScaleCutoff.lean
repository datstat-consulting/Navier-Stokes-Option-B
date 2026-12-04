import PeriodicAffineMovingUniformHorizon

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxHeartbeats 3800000 in
/-- At a fixed root scale, choose a zero-free Fourier list before the
    moving test and after setting its error tolerance. The list works
    uniformly for all tests with the given geometric bounds. -/
theorem SolvesOn.exists_affineMoving_uniform_cutoff_at_fixed_scale
    {T ν b duration M R E L ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hb : b < T) (hduration : 0 ≤ duration) (hM : 1 ≤ M) (hR : 0 ≤ R)
    (hE : 1 ≤ E) (hL : 0 ≤ L) (hε : 0 < ε) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) :
    ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (origin : ℝ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 b) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale origin t))) ((scale : ℝ)⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧ ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
      ∀ (Ψ : ℝ → Space → Space) (K : Set Space), IsCompact K →
        (∀ t ∈ Icc 0 duration, ContDiff ℝ 1 (Ψ t)) →
        (∀ t ∈ Icc 0 duration, tsupport (Ψ t) ⊆ K) →
        ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) (Icc 0 duration ×ˢ univ) →
        ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) (Icc 0 duration ×ˢ univ) →
        (∀ t ∈ Icc 0 duration, ∀ y ∈ tsupport (Ψ t), ‖e t y‖ ≤ R) →
        (∀ t ∈ Icc 0 duration, (∫ y, (‖Ψ t y‖ + ‖fderiv ℝ (Ψ t) y‖)) ≤ L) →
      ∀ z ∈ Icc 0 duration,
        |(∫ t in (0 : ℝ)..z, parabolicAffineMovingLowSourceTrace scale origin M u center e Ψ t) -
          (∫ t in (0 : ℝ)..z, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ t)| ≤ ε := by
  obtain ⟨C, hC, hderiv⟩ := hu.exists_periodicLowFrequencyVelocity_affine_bounds hν.le
  let κ := C * (M ^ (5 / 2 : ℝ) + M ^ (7 / 2 : ℝ) * R ^ 2)
  let D := (κ * E ^ 3) * L
  let η := ε / (1 + duration)
  let tail := η / (1 + 3 * D)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hκ : 0 ≤ κ := mul_nonneg hC
    (add_nonneg (Real.rpow_nonneg hM₀ _) (mul_nonneg (Real.rpow_nonneg hM₀ _) (pow_nonneg hR 2)))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hη : 0 < η := div_pos hε (by positivity)
  have htail : 0 < tail := div_pos hη (by positivity)
  obtain ⟨S₀, hsmall⟩ := hu.exists_small_weighted_tail_on_prefix hb 0 htail
  let S := S₀.erase 0
  refine ⟨S, Finset.notMem_erase _ _, ?_⟩
  intro origin center e hclock hchart hframe Ψ K hK hΨsmooth hΨsupp hΨ hDΨ hcore htest z hz
  have hclock' : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T) :=
    fun t ht => ⟨(hclock ht).1, (hclock ht).2.trans_lt hb⟩
  have hc : ContinuousOn center (Icc 0 duration) := fun t ht => (hchart t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc 0 duration) :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  let f := parabolicAffineMovingLowSourceTrace scale origin M u center e Ψ
  let g := parabolicAffineMovingLowFourierTrace S₀ scale origin M u center e Ψ
  have hf : ContinuousOn f (Icc 0 duration) :=
    hu.continuousOn_parabolicAffineMovingLowSourceTrace hν.le hM hduration scale center e hclock' hc he
      Ψ K hK hΨsmooth hΨsupp hΨ hDΨ
  have hg : ContinuousOn g (Icc 0 duration) :=
    hu.continuousOn_parabolicAffineMovingLowFourierTrace hν.le hM hduration S₀ scale center e hclock' hc he
      Ψ K hK hΨsupp hΨ hDΨ
  have hsub : Icc 0 z ⊆ Icc 0 duration := Icc_subset_Icc_right hz.2
  have hfi : IntervalIntegrable f volume 0 z := (hf.mono hsub).intervalIntegrable_of_Icc hz.1
  have hgi : IntervalIntegrable g volume 0 z := (hg.mono hsub).intervalIntegrable_of_Icc hz.1
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 z) : ‖f t - g t‖ ≤ η := by
    have ht' := hsub ht
    let w (x : Space) := u (x, physicalTime scale origin t)
    let U := periodicLowFrequencyVelocity M w
    let Φ := parabolicAffineLowReceiver scale (e t) U (center t) (Ψ t)
    have ha : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
    have hE₀ : 0 ≤ E := zero_le_one.trans hE
    have hU : ContDiff ℝ 1 U := (smooth_periodicLowFrequencyVelocity M w).of_le (by simp)
    have hdiv : ∀ x, spatialDivergence U x = 0 := hu.periodicLowFrequencyVelocity_divergence_zero (hclock' ht')
    have hcompact : HasCompactSupport (Ψ t) := hK.of_isClosed_subset (isClosed_tsupport _) (hΨsupp t ht')
    obtain ⟨hA, hrem⟩ := hderiv _ (hclock' ht') M hM (center t)
    have hA' : ‖fderiv ℝ U (center t)‖ ≤ κ * (scale : ℝ) ^ 2 := by
      calc
        _ ≤ C * M ^ (5 / 2 : ℝ) := hA
        _ ≤ κ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC
        _ ≤ _ := le_mul_of_one_le_right hκ (one_le_pow₀ hscale)
    have hrem' (y : Space) (hy : y ∈ tsupport (Ψ t)) :
        ‖spatialAffineRemainder U (center t) ((scale : ℝ)⁻¹ • e t y)‖ ≤ κ * (scale : ℝ) := by
      have hdist : ‖(center t + (scale : ℝ)⁻¹ • e t y) - center t‖ ≤ R := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hscale)).trans (hcore t ht' y hy)
      calc
        _ ≤ C * M ^ (7 / 2 : ℝ) * ‖(center t + (scale : ℝ)⁻¹ • e t y) - center t‖ ^ 2 := by
          simpa only [spatialAffineRemainder, add_sub_cancel_left] using hrem (center t + (scale : ℝ)⁻¹ • e t y)
        _ ≤ C * M ^ (7 / 2 : ℝ) * R ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (by positivity)
        _ ≤ κ := by
          dsimp only [κ]
          rw [mul_add]
          linarith only [show 0 ≤ C * M ^ (5 / 2 : ℝ) by positivity]
        _ ≤ _ := le_mul_of_one_le_right hκ hscale
    have hB : ‖(scale : ℝ)⁻¹ • (e t).toContinuousLinearMap‖ ≤ E := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hscale)).trans (hframe t ht').1
    have hΦ (y : Space) : ‖Φ y‖ ≤ (κ * E ^ 3) * (‖Ψ t y‖ + ‖fderiv ℝ (Ψ t) y‖) := by
      calc
        _ ≤ ‖(scale : ℝ)⁻¹ • (e t).toContinuousLinearMap‖ *
            ‖parabolicAffineLowAdjoint scale (e t) U (center t) (Ψ t) y‖ :=
          ((scale : ℝ)⁻¹ • (e t).toContinuousLinearMap).le_opNorm _
        _ ≤ E * ((κ * E) * (E * ‖Ψ t y‖ + ‖fderiv ℝ (Ψ t) y‖)) := by
          have h := norm_parabolicAffineLowAdjoint_le scale (e t) ha U (center t) (Ψ t) hA' hrem' y
          refine mul_le_mul hB (h.trans ?_) (norm_nonneg _) hE₀
          gcongr
          · exact (hframe t ht').2
          · exact (hframe t ht').1
        _ ≤ E * ((κ * E) * (E * ‖Ψ t y‖ + E * ‖fderiv ℝ (Ψ t) y‖)) := by
          gcongr
          exact le_mul_of_one_le_left (norm_nonneg _) hE
        _ = _ := by ring
    have hΨD : Integrable (fun y => ‖Ψ t y‖ + ‖fderiv ℝ (Ψ t) y‖) :=
      ((hΨsmooth t ht').continuous.norm.add ((hΨsmooth t ht').continuous_fderiv one_ne_zero).norm)
        |>.integrable_of_hasCompactSupport
          ((hcompact.comp_left norm_zero).add ((hcompact.fderiv (𝕜 := ℝ)).comp_left norm_zero))
    have hΦL : (∫ y, ‖Φ y‖) ≤ D := by
      have hi : Integrable (fun y => ‖Φ y‖) :=
        (continuous_parabolicAffineLowReceiver scale (e t) hU (hΨsmooth t ht') (center t)).norm
          |>.integrable_of_hasCompactSupport
            ((hasCompactSupport_parabolicAffineLowReceiver scale (e t) U (center t) hcompact).comp_left norm_zero)
      refine (integral_mono hi (hΨD.const_mul _) hΦ).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (htest t ht') (by positivity)
    have htail' : (∑' n : {n // n ∉ S₀}, ‖velocityFourierCoeff w n‖) < tail := by
      simpa only [w, waveWeight, pow_zero, one_mul] using hsmall (physicalTime scale origin t) (hclock ht')
    have htrunc := abs_parabolicAffineLowSource_sub_fourierSum_le scale (e t)
      (hu.smoothPeriodicSolenoidal_slice (hclock' ht')) hU hdiv (hΨsmooth t ht') hcompact (center t) S₀
    rw [Real.norm_eq_abs]
    calc
      _ ≤ 3 * (∫ y, ‖Φ y‖) * (∑' n : {n // n ∉ S₀}, ‖velocityFourierCoeff w n‖) := htrunc
      _ ≤ 3 * D * tail := mul_le_mul (mul_le_mul_of_nonneg_left hΦL (by norm_num)) htail'.le
        (tsum_nonneg fun _ => norm_nonneg _) (by positivity)
      _ ≤ η := by
        dsimp only [tail]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [hη.le]
  have htrunc : |(∫ t in (0 : ℝ)..z, f t) - ∫ t in (0 : ℝ)..z, g t| ≤ ε := by
    rw [← intervalIntegral.integral_sub hfi hgi, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ t in (0 : ℝ)..z, ‖f t - g t‖ := intervalIntegral.norm_integral_le_integral_norm hz.1
      _ ≤ ∫ _ in (0 : ℝ)..z, η :=
        intervalIntegral.integral_mono_on hz.1 (hfi.sub hgi).norm intervalIntegrable_const hpoint
      _ ≤ ε := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        dsimp only [η]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hz.2 hε.le, hε.le]
  have herase : (∫ t in (0 : ℝ)..z, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ t) =
      ∫ t in (0 : ℝ)..z, g t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hz.1] at ht
    exact hu.affineLowFourierTrace_erase_zero hν hmean S₀ scale center e (Ψ t) (hclock' (hsub ht))
  rw [herase]
  exact htrunc

end NavierStokes
