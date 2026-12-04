import HighRatioPayment
import PeriodicAffineDetector

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4700000 in
/-- The raw high-first-input work in a fixed output annulus either pays a
    scale-independent amount in the physical cell or retains its sign and
    half its charge after both inputs are cut at `C * scale^(3/2)`. -/
theorem SolvesOn.rawAnnularHighFirst_payment_or_powerCutoff_charge
    {T ν scale origin r s M B K C d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 1 ≤ scale) (hB : 0 < B) (hK : 0 < K) (hC : 2 * B ≤ C)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (cell : Space) (O : Finset WaveVector)
    (hO : ∀ k ∈ O, frequencyMagnitude k ≤ B * scale) (hM : 2 * M ≤ (C * Real.sqrt scale) * scale)
    (G : ℝ → WaveVector → ComplexVelocity) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    (∀ k ∈ O, ContinuousOn (fun t => G t k) (Icc a b)) →
    (∀ t ∈ Icc a b, (∑ k ∈ O, ‖G t k‖) ≤ K) →
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let first (t : ℝ) (k : WaveVector) := if M < frequencyMagnitude k then c t k else 0
    let R := (C * Real.sqrt scale) * scale
    let full (t : ℝ) := (periodicBandPairing O (G t) (fullConvection (first t) (c t))).re
    let low (t : ℝ) := (periodicBandPairing O (G t)
      (fullConvection (lowInputModes R (first t)) (lowInputModes R (c t)))).re
    0 < d → d ≤ |∫ t in Ioc a b, full t| →
    (ν * d * C ^ 2 / (72 * B * K)) ≤ (dissipationMeasure T ν cell u (Ioc r s)).toReal ∨
      IntegrableOn low (Ioc a b) ∧ ∃ sign : ℝ, |sign| = 1 ∧
        sign * (∫ t in Ioc a b, full t) = |∫ t in Ioc a b, full t| ∧
        d / 2 ≤ sign * (∫ t in Ioc a b, low t) := by
  intro a b hG hCap c first R full low hd hCharge
  have hs₀ : 0 < scale := zero_lt_one.trans_le hscale
  have hC₀ : 0 < C := (mul_pos (by norm_num : 0 < (2 : ℝ)) hB).trans_le hC
  let ratio := C * Real.sqrt scale
  have hRat : 0 < ratio := mul_pos hC₀ (Real.sqrt_pos.mpr hs₀)
  have hR : 0 < R := mul_pos hRat hs₀
  have hsep : 2 * B ≤ ratio := hC.trans
    (le_mul_of_one_le_right hC₀.le (Real.one_le_sqrt.mpr hscale))
  have hkR (k : WaveVector) (hk : k ∈ O) : 2 * frequencyMagnitude k ≤ R := by
    calc
      _ ≤ 2 * (B * scale) := mul_le_mul_of_nonneg_left (hO k hk) (by norm_num)
      _ = (2 * B) * scale := by ring
      _ ≤ R := mul_le_mul_of_nonneg_right hsep hs₀.le
  let J := Icc a b
  let clock := physicalTime scale origin
  have hClockC : Continuous clock := continuous_iff_continuousAt.mpr fun t =>
    (physicalTime_hasDerivAt scale origin t).continuousAt
  have hClock : MapsTo clock J (Icc 0 s) := fun _ ht =>
    ⟨(physicalTime_mem_Ico hs₀.ne' hr hs ht).1,
      (physicalTime_monotone scale origin ht.2).trans_eq (physicalTime_normalizedTime hs₀.ne' origin s)⟩
  have hTime (t : ℝ) (ht : t ∈ J) : clock t ∈ Ico 0 T := ⟨(hClock ht).1, (hClock ht).2.trans_lt hs⟩
  have hDec : UniformFourierDecayOn J c := by
    intro n
    obtain ⟨D, hD, hDecay⟩ := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs n
    exact ⟨D, hD, fun t ht k => hDecay (clock t) (hClock ht) k⟩
  have hc (k : WaveVector) : ContinuousOn (fun t => c t k) J :=
    (hu.continuousOn_velocityFourierCoeff hs k).comp hClockC.continuousOn hClock
  have hFirst : UniformFourierDecayOn J first := hDec.of_multiplier_bound zero_le_one 0 (by
    intro t ht k
    by_cases hk : M < frequencyMagnitude k <;> simp [first, hk, waveWeight])
  have hFirstC (k : WaveVector) : ContinuousOn (fun t => first t k) J := by
    by_cases hk : M < frequencyMagnitude k <;> simp only [first, hk, if_true, if_false]
    · exact hc k
    · exact continuousOn_const
  have hLowDec {v : ℝ → WaveVector → ComplexVelocity} (hv : UniformFourierDecayOn J v) :
      UniformFourierDecayOn J (fun t => lowInputModes R (v t)) := hv.of_multiplier_bound zero_le_one 0 (by
    intro t ht k
    by_cases hk : frequencyMagnitude k ≤ R <;> simp [lowInputModes, hk, waveWeight])
  have hLowC {v : ℝ → WaveVector → ComplexVelocity} (k : WaveVector)
      (hv : ContinuousOn (fun t => v t k) J) : ContinuousOn (fun t => lowInputModes R (v t) k) J := by
    by_cases hk : frequencyMagnitude k ≤ R <;> simp only [lowInputModes, hk, if_true, if_false]
    · exact hv
    · exact continuousOn_const
  have hPairC (v : ℝ → WaveVector → ComplexVelocity)
      (hv : ∀ k ∈ O, ContinuousOn (fun t => v t k) J) :
      ContinuousOn (fun t => (periodicBandPairing O (G t) (v t)).re) J := by
    apply Complex.continuous_re.comp_continuousOn
    unfold periodicBandPairing
    apply continuousOn_finset_sum O
    intro k hk
    apply continuousOn_finset_sum Finset.univ
    intro i _
    exact (Complex.continuous_conj.comp_continuousOn ((continuous_apply i).comp_continuousOn (hG k hk))).mul
      ((continuous_apply i).comp_continuousOn (hv k hk))
  have hFullC : ContinuousOn full J := hPairC _ (fun k _ => continuousOn_fullConvection hFirst hDec (hFirstC) hc k)
  have hLow'C : ContinuousOn low J := hPairC _ (fun k _ =>
    continuousOn_fullConvection (hLowDec hFirst) (hLowDec hDec) (fun k => hLowC k (hFirstC k)) (fun k => hLowC k (hc k)) k)
  have hFullI : IntegrableOn full (Ioc a b) := hFullC.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hLowI : IntegrableOn low (Ioc a b) := hLow'C.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let E (t : ℝ) := cellIntegral cell (gradientSquared (fun x => u (x, clock t)))
  let Q := 36 * B * K / ratio ^ 2
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hPoint (t : ℝ) (ht : t ∈ J) : |full t - low t| ≤ Q * (scale⁻¹ * E t) := by
    have hw := hu.smoothPeriodicSolenoidal_slice (hTime t ht)
    have ha : Summable (fun k => ‖c t k‖) := by
      simpa only [c, clock, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
    obtain ⟨hGrad, hEnergy⟩ := modeGradientPower_of_velocity hw.1 hw.2.1 cell
    have hE₀ : 0 ≤ E t := integral_nonneg (gradientSquared_nonneg _)
    let tail (k : WaveVector) : ComplexVelocity := frequencyUnit • (∑' l, highInputSummand R (c t) k l)
    have hRaw (k : WaveVector) (hk : k ∈ O) := rawHighFirstConvection_eq_low_add_high ha hM (hkR k hk)
    have hEq : full t - low t = (fourierOutputPairing O tail (G t)).re := by
      dsimp only [full, low]
      unfold periodicBandPairing fourierOutputPairing
      simp only [Complex.re_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i _ => ?_
      have h := congrArg (fun z : ComplexVelocity => z i) (hRaw k hk)
      change fullConvection (first t) (c t) k i =
        fullConvection (lowInputModes R (first t)) (lowInputModes R (c t)) k i + tail k i at h
      rw [h, mul_add, Complex.add_re, add_sub_cancel_left]
      exact congrArg Complex.re (mul_comm _ _)
    have hCoeff (k : WaveVector) (hk : k ∈ O) : ‖tail k‖ ≤ (12 * (B * scale) / R ^ 2) * E t := by
      calc
        _ ≤ (12 * frequencyMagnitude k / R ^ 2) * ∑' l, modeGradientPower (c t) l :=
          norm_rawHighInputConvection_le ha hGrad hR (hkR k hk)
        _ ≤ (12 * frequencyMagnitude k / R ^ 2) * E t :=
          mul_le_mul_of_nonneg_left hEnergy
            (div_nonneg (mul_nonneg (by norm_num) (frequencyMagnitude_nonneg k)) (sq_nonneg _))
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hO k hk) (by norm_num)) (sq_nonneg R))
          hE₀
    rw [hEq]
    calc
      _ ≤ ‖fourierOutputPairing O tail (G t)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ k ∈ O, 3 * (‖tail k‖ * ‖G t k‖) := norm_fourierOutputPairing_le_sum _ _
      _ ≤ ∑ k ∈ O, (3 * ((12 * (B * scale) / R ^ 2) * E t)) * ‖G t k‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCoeff k hk) (norm_nonneg _)) (by norm_num)
      _ ≤ (3 * ((12 * (B * scale) / R ^ 2) * E t)) * K := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hCap t ht) (by positivity)
      _ = _ := by dsimp only [Q, R]; field_simp [hs₀.ne', hRat.ne']; ring
  let grad := normalizedGradientIntegral scale origin cell (fun _ => 0) (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  have hGrad := normalizedGradientIntegral_integrableOn_refl (origin := origin) hu.velocitySmooth hs₀ hr hrs hs cell (fun _ => 0)
  have hDebit : |(∫ t in Ioc a b, full t) - ∫ t in Ioc a b, low t| ≤
      (36 * B * K / (ν * C ^ 2)) * (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
    rw [← integral_sub hFullI hLowI]
    calc
      _ ≤ ∫ t in Ioc a b, |full t - low t| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict (Ioc a b)) (fun t => full t - low t))
      _ ≤ ∫ t in Ioc a b, Q * grad t := by
        apply integral_mono_ae (hFullI.sub hLowI).norm (hGrad.const_mul Q)
        filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := a) (b := b))] with t ht
        have hTJ : t ∈ J := Ioc_subset_Icc_self ht
        have hread : grad t = scale⁻¹ * E t := by
          dsimp only [grad]
          rw [normalizedGradientIntegral_refl_eq hu.velocitySmooth hs₀ (hTime t hTJ) cell (fun _ => 0),
            dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) (hTime t hTJ), one_mul]
        change |full t - low t| ≤ Q * grad t
        rw [hread]
        exact hPoint t hTJ
      _ = _ := by
        dsimp only [grad]
        rw [integral_const_mul, normalizedDissipation_integral_eq_refl hu.velocitySmooth hν hs₀ hr hrs hs cell (fun _ => 0)]
        dsimp only [Q, ratio]
        rw [mul_pow, Real.sq_sqrt hs₀.le]
        field_simp [hν.ne', hs₀.ne', hC₀.ne']
  by_cases hPay : ν * d * C ^ 2 / (72 * B * K) ≤ (dissipationMeasure T ν cell u (Ioc r s)).toReal
  · exact Or.inl hPay
  right
  have hSmall := (lt_of_not_ge hPay).le
  have hhalf : |(∫ t in Ioc a b, full t) - ∫ t in Ioc a b, low t| ≤ d / 2 := by
    refine hDebit.trans ((mul_le_mul_of_nonneg_left hSmall (by positivity)).trans_eq ?_)
    field_simp [hν.ne', hB.ne', hK.ne', hC₀.ne']
    ring
  refine ⟨hLowI, ?_⟩
  by_cases hSign : 0 ≤ ∫ t in Ioc a b, full t
  · refine ⟨1, abs_one, by rw [one_mul, abs_of_nonneg hSign], ?_⟩
    rw [abs_of_nonneg hSign] at hCharge
    have h := (abs_le.mp hhalf).2
    linarith only [hCharge, h]
  · refine ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos (le_of_not_ge hSign)], ?_⟩
    rw [abs_of_nonpos (le_of_not_ge hSign)] at hCharge
    have h := (abs_le.mp hhalf).1
    linarith only [hCharge, h]

#print axioms SolvesOn.rawAnnularHighFirst_payment_or_powerCutoff_charge

end NavierStokes
