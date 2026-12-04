import MeasurableHighInputPayment

open Filter MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 1400000 in
/-- The physical gradient budget bounds the weighted sum of positive
    signed shell charges on any finite shell list. -/
theorem sum_weighted_normalizedInputShellCharge_le_of_measurable {T ν scale origin r s ratio B K : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hratio : 0 < ratio) (hB : 0 ≤ B) (hsep : 2 * B ≤ ratio)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale) (G : ℝ → WaveVector → ComplexVelocity)
    (phase : ℂ) (hphase : ‖phase‖ ≤ 1) (J : Finset ℕ)
    (hmeas : ∀ k ∈ S, AEStronglyMeasurable (fun τ => G τ k)
      (volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))))
    (hG : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (∑ k ∈ S, ‖G τ k‖) ≤ K) :
    (∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * normalizedInputShellCharge S scale origin ratio r s u G phase j) ≤
      (144 * B * K / ratio ^ 2) * scale * ((dissipationMeasure T ν base u (Ioc r s)).toReal / ν) := by
  let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
  let H := normalizedInputShellPairing S scale origin ratio u G
  let W (j : ℕ) := ((2 : ℝ) ^ j) ^ 2
  let D := normalizedGradientIntegral scale origin base (fun _ => 0) (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  let C := 144 * B * K / ratio ^ 2
  have hD := normalizedGradientIntegral_integrableOn_refl (origin := origin) hu.velocitySmooth hscale hr hrs hs base (fun _ => 0)
  have hae : ∀ᵐ τ ∂volume.restrict I, τ ∈ I := ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)
  have hH (j : ℕ) : IntegrableOn (H j) I := by
    have hlowRatio : ratio ≤ (2 : ℝ) ^ j * ratio :=
      le_mul_of_one_le_left hratio.le (one_le_pow₀ (by norm_num))
    have hhighRatio : ratio ≤ (2 : ℝ) ^ (j + 1) * ratio :=
      le_mul_of_one_le_left hratio.le (one_le_pow₀ (by norm_num))
    have hlow := hu.integrableOn_normalizedHighInputPairing_of_measurable hscale
      (hratio.trans_le hlowRatio) hB (hsep.trans hlowRatio) hr hrs hs base S hS G hmeas hG
    have hhigh := hu.integrableOn_normalizedHighInputPairing_of_measurable hscale
      (hratio.trans_le hhighRatio) hB (hsep.trans hhighRatio) hr hrs hs base S hS G hmeas hG
    apply (hlow.sub hhigh).congr
    filter_upwards [hae] with τ hτ
    exact (normalizedInputShellPairing_eq_high_sub hu
      (physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)) hscale.le hratio.le S G j).symm
  have hcharge (j : ℕ) : normalizedInputShellCharge S scale origin ratio r s u G phase j ≤ ∫ τ in I, ‖H j τ‖ := by
    apply max_le (integral_nonneg fun _ => norm_nonneg _)
    calc
      _ ≤ ‖phase * ∫ τ in I, H j τ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ ≤ ‖∫ τ in I, H j τ‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hphase
      _ ≤ _ := norm_integral_le_integral_norm _
  have hsum : (∫ τ in I, ∑ j ∈ J, W j * ‖H j τ‖) ≤ ∫ τ in I, C * D τ := by
    apply integral_mono_ae (integrable_finset_sum _ (fun j _ => (hH j).norm.const_mul _)) (hD.const_mul C)
    filter_upwards [hae, hG] with τ hτ hGτ
    exact sum_weighted_norm_normalizedInputShellPairing_le hu hscale hratio hB hsep
      (physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)) S hS G hGτ base J
  calc
    _ ≤ ∑ j ∈ J, W j * (∫ τ in I, ‖H j τ‖) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcharge j) (sq_nonneg _)
    _ = ∫ τ in I, ∑ j ∈ J, W j * ‖H j τ‖ := by
      rw [integral_finset_sum _ (fun j _ => (hH j).norm.const_mul (W j))]
      simp only [integral_const_mul]
    _ ≤ _ := hsum
    _ = _ := by
      rw [integral_const_mul, normalizedDissipation_integral_eq_refl hu.velocitySmooth hν hscale hr hrs hs base (fun _ => 0)]
      exact (mul_assoc _ _ _).symm

/-- Positive shell charge above the `scale^(3/2)` input cutoff yields a
    payment with a floor independent of the physical root scale. -/
theorem physical_payment_of_positive_inputShell_charge_of_measurable {T ν scale origin r s B K C d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 1 ≤ scale) (hB : 0 < B) (hK : 0 < K) (hC : 2 * B ≤ C)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space) (S : Finset WaveVector)
    (hS : ∀ k ∈ S, frequencyMagnitude k ≤ B * scale) (G : ℝ → WaveVector → ComplexVelocity)
    (phase : ℂ) (hphase : ‖phase‖ ≤ 1) (J : Finset ℕ)
    (hmeas : ∀ k ∈ S, AEStronglyMeasurable (fun τ => G τ k)
      (volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s))))
    (hG : ∀ᵐ τ ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (∑ k ∈ S, ‖G τ k‖) ≤ K)
    (hcharge : d ≤ ∑ j ∈ J, normalizedInputShellCharge S scale origin (C * Real.sqrt scale) r s u G phase j) :
    ν * d * C ^ 2 / (144 * B * K) ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal := by
  let ratio := C * Real.sqrt scale
  have hscale₀ := zero_lt_one.trans_le hscale
  have hC₀ := (mul_pos (by norm_num : 0 < (2 : ℝ)) hB).trans_le hC
  have hsqrt : 1 ≤ Real.sqrt scale := (Real.le_sqrt zero_le_one hscale₀.le).mpr (by simpa using hscale)
  have hratio : 0 < ratio := mul_pos hC₀ (Real.sqrt_pos.mpr hscale₀)
  have hsep : 2 * B ≤ ratio := hC.trans (le_mul_of_one_le_right hC₀.le hsqrt)
  have hweighted := sum_weighted_normalizedInputShellCharge_le_of_measurable hu hν hscale₀ hratio hB.le hsep
    hr hrs hs base S hS G phase hphase J hmeas hG
  have hsum : (∑ j ∈ J, normalizedInputShellCharge S scale origin ratio r s u G phase j) ≤
      ∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * normalizedInputShellCharge S scale origin ratio r s u G phase j := by
    apply Finset.sum_le_sum
    intro j _
    apply le_mul_of_one_le_left (le_max_left _ _)
    exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hdom := hcharge.trans (hsum.trans hweighted)
  let P := (dissipationMeasure T ν base u (Ioc r s)).toReal
  have heq : (144 * B * K / ratio ^ 2) * scale * (P / ν) = (144 * B * K) * P / (ν * C ^ 2) := by
    dsimp only [ratio]
    rw [mul_pow, Real.sq_sqrt hscale₀.le]
    field_simp [hscale₀.ne', hC₀.ne', hν.ne']
  change d ≤ (144 * B * K / ratio ^ 2) * scale * (P / ν) at hdom
  rw [heq] at hdom
  apply (div_le_iff₀ (by positivity : 0 < 144 * B * K)).mpr
  nlinarith only [(le_div_iff₀ (mul_pos hν (sq_pos_of_pos hC₀))).mp hdom]


end NavierStokes
