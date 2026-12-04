import PeriodicDiffusionCommutator
import PeriodicWeightedAnnular

/-!
# The diffusion error in the periodic Gaussian energy identity

Weighted annular ellipticity controls the scale factor in the differentiated
mask. The resulting commutator bound is uniform over finite sets of shells.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

private theorem lintegral_periodicSignal_sq_eq (f : PeriodicSignalL2) :
    (∫⁻ y : PacketTorus, ‖f y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm, Lp.enorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  change (∫⁻ y : PacketTorus, ‖f y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) =
    ((∫⁻ y : PacketTorus, ‖f y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) ^ (1 / (2 : ℝ))) ^ (2 : ℕ)
  rw [← ENNReal.rpow_natCast ((∫⁻ y : PacketTorus, ‖f y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) ^ (1 / (2 : ℝ))) 2,
    ← ENNReal.rpow_mul]
  norm_num

private theorem sqrt_mul_sqrt_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt x * Real.sqrt y ≤ x + y := by
  nlinarith only [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy, hx, hy]

theorem periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (ha₀ : ∀ z, 0 ≤ a z)
    (E : Finset WaveVector) (j : Fin 3) (f : PeriodicSignalL2) :
    let Q := periodicDyadicAmbientAntiWick a ha ha₁
    let df := periodicSpectralDerivative E j f
    0 ≤ (⟪Q df, df⟫_ℂ).re := by
  intro Q df
  have hzero : UnitAddTorus.mFourierCoeff df 0 = 0 := by
    simp only [df, periodicSpectralDerivative_apply, mFourierCoeff_periodicModeSynthesis]
    split_ifs <;> simp
  exact periodicAmbientAntiWick_quadratic_nonneg (fun k => periodicGaussianWindow (periodicDyadicScale k))
    periodicDyadicBandModes periodicDyadicBand (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) a ha ha₁ ha₀ ⟨df, (mem_periodicMeanZero _).mpr hzero⟩

private theorem SolvesOn.continuousOn_periodicModeSection {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity}
    {pressure : Pressure} (hu : SolvesOn (before T) ν u₀ u pressure) (hr : 0 ≤ r) (hs : s < T)
    (E : Finset WaveVector) (i : Fin 3) :
    ContinuousOn (fun t => periodicModeSynthesis E (fun n => velocityFourierCoeff (fun x => u (x, t)) n i))
      (Icc r s) := by
  apply continuousOn_finset_sum
  intro n _
  have hc := (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  exact ((continuous_apply i).comp_continuousOn hc).smul continuousOn_const

/-- The sum of the diffusion commutators in the periodic energy identity.
    The leading coefficient is independent of the tail order and the number
    of active shells. The derivative masks are represented as `M j * b j`. -/
theorem abs_periodicDyadicDiffusion_commutator_le :
    ∃ A ≥ (0 : ℝ), ∀ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {D₀ B : ℝ}, 0 ≤ D₀ → 0 ≤ B →
      ∀ (K : Finset ℤ) (E : Finset WaveVector) (a : PeriodicFramePhase → ℝ)
        (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1), (∀ z, 0 ≤ a z) →
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (0 : WaveVector) ∉ E →
      (∀ k ∉ K, ∀ z, a (k, z) = 0) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        Real.sqrt (a (k, z)) ≤ D₀ * Real.sqrt (a (k, w))) →
      ∀ (M : Fin 3 → ℝ) (b : Fin 3 → PeriodicFramePhase → ℝ),
      (∀ j, Measurable (b j)) → (∀ j z, |b j z| ≤ 1) →
      (∀ j, PeriodicMaskDerivative a (b j) j (M j)) →
      (∀ j k, k ∉ K → ∀ z, b j (k, z) = 0) →
      (∀ j z, |M j * b j z| ≤ B / L * periodicDyadicScale z.1 * a z) →
      ∀ c : WaveVector → ℂ,
      let F := periodicModeSynthesis E c
      let D := periodicSpectralDerivative E
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      |∑ j : Fin 3, (⟪D j (Q F) - Q (D j F), D j F⟫_ℂ).re| ≤
        (3 * B * (36 * (D₀ * A) ^ 2 + 1)) / L * ∑ j : Fin 3, (⟪Q (D j F), D j F⟫_ℂ).re +
        (108 * B * C ^ 2) / L ^ N * ∑ j : Fin 3, ‖D j F‖ ^ 2 := by
  obtain ⟨A, hA, hEll⟩ := periodic_weighted_annular_ellipticity_antiWick
  refine ⟨A, hA, fun N => ?_⟩
  obtain ⟨C, hC, hEll⟩ := hEll N
  refine ⟨C, hC, ?_⟩
  intro L hL D₀ B hD₀ hB K E a ha ha₁ ha₀ hE hE₀ haK hnear M b hb hb₁ hda hbK hweight c F D Q
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hBL : 0 ≤ B / L := div_nonneg hB hLp.le
  have ha_le (z : PeriodicFramePhase) : a z ≤ 1 := (le_abs_self _).trans (ha₁ z)
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  have hg (k : ℤ) : (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1 :=
    lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)
  have hp (n : WaveVector) (hn : n ≠ 0) : (∑' k : ℤ, periodicBandWeight (periodicDyadicBandModes k)
      (periodicDyadicBand k) n) = 1 := tsum_periodicDyadicBandWeight_eq_one hn
  let V := periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand
  have hF₀ : UnitAddTorus.mFourierCoeff F 0 = 0 := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E c) 0 = 0
    rw [mFourierCoeff_periodicModeSynthesis, if_neg hE₀]
  have hD₁ (j : Fin 3) : UnitAddTorus.mFourierCoeff (D j F) 0 = 0 := by
    change UnitAddTorus.mFourierCoeff (periodicSpectralDerivative E j F) 0 = 0
    rw [periodicSpectralDerivative_apply, mFourierCoeff_periodicModeSynthesis, if_neg hE₀]
  let f : PeriodicMeanZeroL2 := ⟨F, (mem_periodicMeanZero _).mpr hF₀⟩
  let df (j : Fin 3) : PeriodicMeanZeroL2 := ⟨D j F, (mem_periodicMeanZero _).mpr (hD₁ j)⟩
  let U (z : PeriodicFramePhase) := periodicDyadicScale z.1 * Real.sqrt (a z) * ‖V F z‖
  let W (j : Fin 3) (z : PeriodicFramePhase) := Real.sqrt (a z) * ‖V (D j F) z‖
  let X := ∫ z, U z ^ 2 ∂periodicMultiscaleMeasure
  let Y (j : Fin 3) := ∫ z, W j z ^ 2 ∂periodicMultiscaleMeasure
  let visc (j : Fin 3) := (⟪Q (D j F), D j F⟫_ℂ).re
  let diss := ∑ j, visc j
  let grad := ∑ j, ‖D j F‖ ^ 2
  have hX₀ : 0 ≤ X := integral_nonneg fun _ => sq_nonneg _
  have hY₀ (j : Fin 3) : 0 ≤ Y j := integral_nonneg fun _ => sq_nonneg _
  have hVisc₀ (j : Fin 3) : 0 ≤ visc j :=
    periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg a ha ha₁ ha₀ E j F
  have hDiss₀ : 0 ≤ diss := Finset.sum_nonneg fun j _ => hVisc₀ j
  have hGrad₀ : 0 ≤ grad := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU := integral_sq_periodicDyadicWeightedTransform K a ha ha_le haK f
    periodicDyadicScale (fun k => (periodicDyadicScale_pos k).le)
  have hW (j : Fin 3) := integral_sq_periodicDyadicWeightedTransform K a ha ha_le haK (df j)
    (fun _ => 1) (fun _ => zero_le_one)
  have hY (j : Fin 3) : Y j = visc j := by
    have h : ENNReal.ofReal (Y j) = ENNReal.ofReal (visc j) := calc
      _ = ∑ k ∈ K, periodicDyadicWeightedShellPower (fun z => ENNReal.ofReal (Real.sqrt (a (k, z)))) k (df j) := by
        simpa only [one_mul, ENNReal.ofReal_one, one_pow] using (hW j).2
      _ = _ := sum_periodicDyadicWeightedShellPower_eq_antiWick K a ha ha₀ ha₁ haK (df j)
    exact (ENNReal.ofReal_eq_ofReal_iff (hY₀ j) (hVisc₀ j)).mp h
  let annular := (D₀ * A) ^ 2 * diss + (C / L ^ N) ^ 2 * grad
  have hannular₀ : 0 ≤ annular := add_nonneg (mul_nonneg (sq_nonneg _) hDiss₀) (mul_nonneg (sq_nonneg _) hGrad₀)
  have hX : X ≤ 36 * annular := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hannular₀)).mp
    have hDiss : ENNReal.ofReal diss = ∑ j, ENNReal.ofReal (visc j) :=
      ENNReal.ofReal_sum_of_nonneg fun j _ => hVisc₀ j
    have hGrad : ENNReal.ofReal grad = ∑ j, ∫⁻ y : PacketTorus, ‖D j F y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure := by
      rw [show grad = ∑ j, ‖D j F‖ ^ 2 from rfl, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun j _ => (lintegral_periodicSignal_sq_eq (D j F)).symm
    calc
      ENNReal.ofReal X = ∑ k ∈ K, ENNReal.ofReal (periodicDyadicScale k) ^ (2 : ℕ) *
          periodicDyadicWeightedShellPower (fun z => ENNReal.ofReal (Real.sqrt (a (k, z)))) k F := hU.2
      _ ≤ 36 * ((ENNReal.ofReal D₀ * ENNReal.ofReal A) ^ (2 : ℕ) * (∑ j, ENNReal.ofReal (visc j)) +
          ENNReal.ofReal (C / L ^ N) ^ (2 : ℕ) * (∑ j, ∫⁻ y : PacketTorus,
            ‖D j F y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure)) :=
        hEll hLp D₀ K E a ha ha₁ ha₀ hE haK hnear F
      _ = _ := by
        rw [show annular = (D₀ * A) ^ 2 * diss + (C / L ^ N) ^ 2 * grad from rfl,
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (36 : ℝ)), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) hDiss₀) (mul_nonneg (sq_nonneg _) hGrad₀),
          ENNReal.ofReal_mul (sq_nonneg (D₀ * A)), ENNReal.ofReal_mul (sq_nonneg (C / L ^ N)),
          ENNReal.ofReal_pow (mul_nonneg hD₀ hA), ENNReal.ofReal_pow (div_nonneg hC (pow_nonneg hLp.le _)),
          ENNReal.ofReal_mul hD₀, hDiss, hGrad]
  have hcomm (j : Fin 3) : ‖⟪D j (Q F) - Q (D j F), D j F⟫_ℂ‖ ≤
      (B / L) * (Real.sqrt X * Real.sqrt (Y j)) := by
    have h := norm_periodicSpectralDerivative_antiWick_commutator_inner_le j (M j) g
      periodicDyadicBandModes periodicDyadicBand hg hp a (b j) ha ha₁ (hb j) (hb₁ j) (hda j)
      (↑K : Set ℤ) haK (fun k hk => hbK j k hk) E hE hE₀ c periodicDyadicScale
      (fun k => (periodicDyadicScale_pos k).le) (B / L) hBL ha₀ (hweight j)
    exact h (by simpa only [ENNReal.ofReal_ofNat] using hU.1)
      (by simpa only [ENNReal.ofReal_ofNat, one_mul] using (hW j).1)
  have hsum (j : Fin 3) : |(⟪D j (Q F) - Q (D j F), D j F⟫_ℂ).re| ≤
      (B / L) * (36 * annular + diss) := by
    have hle : Y j ≤ diss := (hY j).trans_le (Finset.single_le_sum (fun i _ => hVisc₀ i) (Finset.mem_univ j))
    exact (Complex.abs_re_le_norm _).trans ((hcomm j).trans (mul_le_mul_of_nonneg_left
      ((sqrt_mul_sqrt_le_add hX₀ (hY₀ j)).trans (add_le_add hX hle)) hBL))
  have hpow : 1 ≤ L ^ N := one_le_pow₀ hL
  have htail : 108 * (B / L) * (C / L ^ N) ^ 2 ≤ (108 * B * C ^ 2) / L ^ N := by
    have hcL : B / L ≤ B := (div_le_iff₀ hLp).mpr (le_mul_of_one_le_right hB hL)
    have hCL : (C / L ^ N) ^ 2 ≤ C ^ 2 / L ^ N := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg C) (pow_pos hLp _) (le_mul_of_one_le_right
        (pow_nonneg hLp.le _) hpow |>.trans_eq (pow_two (L ^ N)).symm)
    calc
      _ ≤ (108 * B) * (C ^ 2 / L ^ N) := mul_le_mul
        (mul_le_mul_of_nonneg_left hcL (by norm_num)) hCL (sq_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ j, |(⟪D j (Q F) - Q (D j F), D j F⟫_ℂ).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, (B / L) * (36 * annular + diss) := Finset.sum_le_sum fun j _ => hsum j
    _ = (3 * B * (36 * (D₀ * A) ^ 2 + 1)) / L * diss +
        (108 * (B / L) * (C / L ^ N) ^ 2) * grad := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, annular]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right htail hGrad₀)

/-- The periodic energy inequality on a regular block after absorbing half
    of the localized viscous form. The projected nonlinear work stays in the
    balance with its sign. -/
theorem exists_integral_periodicDyadic_energy_le :
    ∃ A ≥ (0 : ℝ), ∀ N : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity} {pressure : Pressure},
      SolvesOn (before T) ν u₀ u pressure → 0 < ν → 0 ≤ r → r ≤ s → s < T →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {D₀ B : ℝ}, 0 ≤ D₀ → 0 ≤ B →
      6 * B * (36 * (D₀ * A) ^ 2 + 1) ≤ L →
      ∀ (K : Finset ℤ) (E : Finset WaveVector) (a : PeriodicFramePhase → ℝ)
        (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1), (∀ z, 0 ≤ a z) →
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (0 : WaveVector) ∉ E →
      (∀ k ∉ K, ∀ z, a (k, z) = 0) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        Real.sqrt (a (k, z)) ≤ D₀ * Real.sqrt (a (k, w))) →
      ∀ (M : Fin 3 → ℝ) (b : Fin 3 → PeriodicFramePhase → ℝ),
      (∀ j, Measurable (b j)) → (∀ j z, |b j z| ≤ 1) →
      (∀ j, PeriodicMaskDerivative a (b j) j (M j)) →
      (∀ j k, k ∉ K → ∀ z, b j (k, z) = 0) →
      (∀ j z, |M j * b j z| ≤ B / L * periodicDyadicScale z.1 * a z) →
      ∀ i : Fin 3,
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let F (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
      let D := periodicSpectralDerivative E
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let P (t : ℝ) := periodicModeSynthesis E (fun n => fullProjectedConvection (c t) (c t) n i)
      (⟪Q (F s), F s⟫_ℂ).re / 2 - (⟪Q (F r), F r⟫_ℂ).re / 2 +
        ν / 2 * (∫ t in r..s, ∑ j : Fin 3, (⟪Q (D j (F t)), D j (F t)⟫_ℂ).re) +
        (∫ t in r..s, (⟪Q (P t), F t⟫_ℂ).re) ≤
        ν * ((108 * B * C ^ 2) / L ^ N) * (∫ t in r..s, ∑ j : Fin 3, ‖D j (F t)‖ ^ 2) := by
  obtain ⟨A, hA, hComm⟩ := abs_periodicDyadicDiffusion_commutator_le
  refine ⟨A, hA, fun N => ?_⟩
  obtain ⟨C, hC, hComm⟩ := hComm N
  refine ⟨C, hC, ?_⟩
  intro T ν r s u₀ u pressure hu hν hr hrs hs L hL D₀ B hD₀ hB habsorb K E a ha ha₁ ha₀ hE hE₀ haK hnear M b hb hb₁ hda hbK hweight i c F D Q P
  let I := Icc r s
  let diss (t : ℝ) := ∑ j : Fin 3, (⟪Q (D j (F t)), D j (F t)⟫_ℂ).re
  let comm (t : ℝ) := ∑ j : Fin 3, (⟪D j (Q (F t)) - Q (D j (F t)), D j (F t)⟫_ℂ).re
  let grad (t : ℝ) := ∑ j : Fin 3, ‖D j (F t)‖ ^ 2
  let work (t : ℝ) := (⟪Q (P t), F t⟫_ℂ).re
  let tail := (108 * B * C ^ 2) / L ^ N
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hsmall : (3 * B * (36 * (D₀ * A) ^ 2 + 1)) / L ≤ 1 / 2 :=
    (div_le_iff₀ hLp).mpr (by linarith only [habsorb])
  have hdiss₀ (t : ℝ) : 0 ≤ diss t := Finset.sum_nonneg fun j _ =>
    periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg a ha ha₁ ha₀ E j (F t)
  have hbound (t : ℝ) : -ν * comm t ≤ (ν / 2) * diss t + (ν * tail) * grad t := by
    have hDiff := hComm hL hD₀ hB K E a ha ha₁ ha₀ hE hE₀ haK hnear M b hb hb₁ hda hbK hweight (fun n => c t n i)
    have h : |comm t| ≤ (3 * B * (36 * (D₀ * A) ^ 2 + 1)) / L * diss t + tail * grad t := hDiff
    have h' := (neg_le_abs (comm t)).trans (h.trans (add_le_add
      (mul_le_mul_of_nonneg_right hsmall (hdiss₀ t)) le_rfl))
    calc
      _ ≤ ν * ((1 / 2) * diss t + tail * grad t) := by
        rw [neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left h' hν.le
      _ = _ := by ring
  have hsub : I ⊆ Icc 0 s := Icc_subset_Icc_left hr
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc 0 s) := hu.continuousOn_velocityFourierCoeff hs n
  have hF : ContinuousOn F I := hu.continuousOn_periodicModeSection hr hs E i
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hP : ContinuousOn P I := by
    apply continuousOn_finset_sum
    intro n _
    have hn := (smooth_lerayMode n).continuous.comp_continuousOn ((continuousOn_fullConvection hdec hdec hc hc n).mono hsub)
    exact ((continuous_apply i).comp_continuousOn hn).smul continuousOn_const
  have hpair {v w : ℝ → PeriodicSignalL2} (hv : ContinuousOn v I) (hw : ContinuousOn w I) :
      ContinuousOn (fun t => (⟪v t, w t⟫_ℂ).re) I := Complex.continuous_re.comp_continuousOn (hv.inner hw)
  have hQF := Q.continuous.comp_continuousOn hF
  have hD (j : Fin 3) := (D j).continuous.comp_continuousOn hF
  have hQD (j : Fin 3) := Q.continuous.comp_continuousOn (hD j)
  have hDQ (j : Fin 3) := (D j).continuous.comp_continuousOn hQF
  have hdi : IntervalIntegrable diss volume r s := (continuousOn_finset_sum Finset.univ
    (fun j _ => hpair (hQD j) (hD j))).intervalIntegrable_of_Icc hrs
  have hci : IntervalIntegrable comm volume r s := (continuousOn_finset_sum Finset.univ
    (fun j _ => hpair ((hDQ j).sub (hQD j)) (hD j))).intervalIntegrable_of_Icc hrs
  have hgi : IntervalIntegrable grad volume r s := (continuousOn_finset_sum Finset.univ
    (fun j _ => (hD j).norm.pow 2)).intervalIntegrable_of_Icc hrs
  have hwi : IntervalIntegrable work volume r s := (hpair (Q.continuous.comp_continuousOn hP) hF).intervalIntegrable_of_Icc hrs
  have hQ : Q.adjoint = Q := periodicAmbientAntiWick_adjoint_eq _ _ _
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) a ha ha₁
  have hbalance := hu.integral_static_fourier_energy_eq hν hr hrs hs E Q hQ i
  change (∫ t in r..s, -ν * diss t - ν * comm t - work t) =
    (⟪Q (F s), F s⟫_ℂ).re / 2 - (⟪Q (F r), F r⟫_ℂ).re / 2 at hbalance
  rw [intervalIntegral.integral_sub ((hdi.const_mul (-ν)).sub (hci.const_mul ν)) hwi,
    intervalIntegral.integral_sub (hdi.const_mul (-ν)) (hci.const_mul ν),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hbalance
  have hab := intervalIntegral.integral_mono_on hrs (hci.const_mul (-ν))
    ((hdi.const_mul (ν / 2)).add (hgi.const_mul (ν * tail))) (fun t _ => hbound t)
  rw [intervalIntegral.integral_add (hdi.const_mul (ν / 2)) (hgi.const_mul (ν * tail)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hab
  change (⟪Q (F s), F s⟫_ℂ).re / 2 - (⟪Q (F r), F r⟫_ℂ).re / 2 +
    ν / 2 * (∫ t in r..s, diss t) + (∫ t in r..s, work t) ≤ (ν * tail) * (∫ t in r..s, grad t)
  linarith only [hbalance, hab]

theorem SolvesOn.integral_periodicDyadic_energy_le {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity}
    {pressure : Pressure} (hu : SolvesOn (before T) ν u₀ u pressure) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) :
    ∃ A ≥ (0 : ℝ), ∀ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {D₀ B : ℝ}, 0 ≤ D₀ → 0 ≤ B →
      6 * B * (36 * (D₀ * A) ^ 2 + 1) ≤ L →
      ∀ (K : Finset ℤ) (E : Finset WaveVector) (a : PeriodicFramePhase → ℝ)
        (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1), (∀ z, 0 ≤ a z) →
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (0 : WaveVector) ∉ E →
      (∀ k ∉ K, ∀ z, a (k, z) = 0) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        Real.sqrt (a (k, z)) ≤ D₀ * Real.sqrt (a (k, w))) →
      ∀ (M : Fin 3 → ℝ) (b : Fin 3 → PeriodicFramePhase → ℝ),
      (∀ j, Measurable (b j)) → (∀ j z, |b j z| ≤ 1) →
      (∀ j, PeriodicMaskDerivative a (b j) j (M j)) →
      (∀ j k, k ∉ K → ∀ z, b j (k, z) = 0) →
      (∀ j z, |M j * b j z| ≤ B / L * periodicDyadicScale z.1 * a z) →
      ∀ i : Fin 3,
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let F (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
      let D := periodicSpectralDerivative E
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let P (t : ℝ) := periodicModeSynthesis E (fun n => fullProjectedConvection (c t) (c t) n i)
      (⟪Q (F s), F s⟫_ℂ).re / 2 - (⟪Q (F r), F r⟫_ℂ).re / 2 +
        ν / 2 * (∫ t in r..s, ∑ j : Fin 3, (⟪Q (D j (F t)), D j (F t)⟫_ℂ).re) +
        (∫ t in r..s, (⟪Q (P t), F t⟫_ℂ).re) ≤
        ν * ((108 * B * C ^ 2) / L ^ N) * (∫ t in r..s, ∑ j : Fin 3, ‖D j (F t)‖ ^ 2) := by
  obtain ⟨A, hA, hEnergy⟩ := exists_integral_periodicDyadic_energy_le
  refine ⟨A, hA, fun N => ?_⟩
  obtain ⟨C, hC, h⟩ := hEnergy N
  exact ⟨C, hC, h hu hν hr hrs hs⟩

/-- Parseval's identity on a finite periodic Fourier section. -/
theorem norm_sq_periodicModeSynthesis (E : Finset WaveVector) (c : WaveVector → ℂ) :
    ‖periodicModeSynthesis E c‖ ^ 2 = ∑ n ∈ E, ‖c n‖ ^ 2 := by
  let F := periodicModeSynthesis E c
  have hinner : ⟪F, F⟫_ℂ = ∑ n ∈ E, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = ∑ n ∈ E, (starRingEnd ℂ) (c n) * UnitAddTorus.mFourierCoeff F n := by
        change ⟪∑ n ∈ E, c n • UnitAddTorus.mFourierBasis n, F⟫_ℂ = _
        simp only [sum_inner, inner_smul_left, ← mFourierCoeff_eq_inner_basis]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro n hn
        change (starRingEnd ℂ) (c n) * UnitAddTorus.mFourierCoeff (periodicModeSynthesis E c) n = _
        rw [mFourierCoeff_periodicModeSynthesis, if_pos hn, ← RCLike.inner_apply', inner_self_eq_norm_sq_to_K]
        exact (Complex.ofReal_pow ‖c n‖ 2).symm
  calc
    _ = Complex.reCLM ⟪F, F⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      exact congrArg Complex.reCLM (Complex.ofReal_pow ‖F‖ 2)
    _ = _ := by rw [hinner, map_sum]; rfl

/-- The unweighted gradient on a finite Fourier section is bounded by the
    full physical gradient energy. -/
theorem sum_periodicSpectralDerivative_norm_sq_le_cellGradient (E : Finset WaveVector) {w : Space → Space}
    (hw : ContDiff ℝ ∞ w) (hper : PeriodicField w) (x₀ : Space) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      ‖periodicSpectralDerivative E j (periodicModeSynthesis E (fun n => velocityFourierCoeff w n i))‖ ^ 2) ≤
      cellIntegral x₀ (gradientSquared w) := by
  let p (i j : Fin 3) (n : WaveVector) := ‖(frequencyUnit * (n j : ℂ)) * velocityFourierCoeff w n i‖ ^ 2
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ n ∈ E, p i j n := by
      simp only [periodicSpectralDerivative_synthesis, norm_sq_periodicModeSynthesis, p]
    _ = ∑ n ∈ E, ∑ i : Fin 3, ∑ j : Fin 3, p i j n := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := E)]
    _ = ∑ n ∈ E, ∑ i : Fin 3, ‖gradientAmplitude w (n, i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro n _
      exact Finset.sum_congr rfl fun i _ => (gradientAmplitude_sq_eq_sum w n i).symm
    _ = ∑ n ∈ E, frequencyMagnitude n ^ 2 * velocityModeEnergy w n := by
      simp only [gradientAmplitude, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (frequencyMagnitude_nonneg _), mul_pow, ← Finset.mul_sum, velocityModeEnergy]
    _ ≤ _ := by
      have h := frequency_sq_mul_velocityModeEnergy_hasSum hw hper x₀
      exact (h.summable.sum_le_tsum E (fun n _ => mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg w n))).trans_eq h.tsum_eq

/-- The finite Fourier section inherits the Leray budget on any regular
    physical block, uniformly in the section. -/
theorem SolvesOn.periodicSpectralGradient_budget {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity}
    {pressure : Pressure} (hu : SolvesOn (before T) ν u₀ u pressure) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (E : Finset WaveVector) (x₀ : Space) :
    ν * (∫ t in r..s, ∑ i : Fin 3, ∑ j : Fin 3,
      ‖periodicSpectralDerivative E j (periodicModeSynthesis E
        (fun n => velocityFourierCoeff (fun x => u (x, t)) n i))‖ ^ 2) ≤ cellEnergy x₀ u₀ / 2 := by
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let f (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
  let G (t : ℝ) := ∑ i : Fin 3, ∑ j : Fin 3, ‖periodicSpectralDerivative E j (f i t)‖ ^ 2
  let d := dissipationDensity T ν x₀ u
  have hf (i : Fin 3) : ContinuousOn (f i) (Icc r s) := hu.continuousOn_periodicModeSection hr hs E i
  have hG : ContinuousOn G (Icc r s) := continuousOn_finset_sum Finset.univ fun i _ =>
    continuousOn_finset_sum Finset.univ fun j _ =>
      (((periodicSpectralDerivative E j).continuous.comp_continuousOn (hf i)).norm.pow 2)
  have hd_on := dissipationDensity_integrableOn (ν := ν) hu.velocitySmooth hs x₀
  have hdi : IntervalIntegrable d volume r s := (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr
    (hd_on.mono_set (show Ioc r s ⊆ Icc 0 s from fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩))
  have hdr : IntervalIntegrable d volume 0 r := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
    (hd_on.mono_set (show Ioc 0 r ⊆ Icc 0 s from fun _ ht => ⟨ht.1.le, ht.2.trans hrs⟩))
  have hbudget := periodic_energy_identity hu (hr.trans hrs) hs x₀
  have hd0 : 0 ≤ ∫ t in 0..r, d t := intervalIntegral.integral_nonneg_of_forall hr (dissipationDensity_nonneg hν.le T x₀ u)
  have he0 := cellEnergy_nonneg x₀ (fun x => u (x, s))
  have hblock : (∫ t in r..s, d t) ≤ cellEnergy x₀ u₀ / 2 := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals hdr hdi
    change cellEnergy x₀ (fun x => u (x, s)) + 2 * (∫ t in 0..s, d t) = cellEnergy x₀ u₀ at hbudget
    linarith only [hadj, hbudget, hd0, he0]
  calc
    _ = ∫ t in r..s, ν * G t := (intervalIntegral.integral_const_mul ..).symm
    _ ≤ ∫ t in r..s, d t := by
      apply intervalIntegral.integral_mono_on hrs ((hG.intervalIntegrable_of_Icc hrs).const_mul ν) hdi
      intro t ht
      have ht' : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
      have hper (x : Space) (j : Fin 3) : u (x + basis j, t) = u (x, t) :=
        hu.velocityPeriodic (x, t) ((mem_before (x, t) T).mpr ht') j
      have h := sum_periodicSpectralDerivative_norm_sq_le_cellGradient E
        (smooth_space_slice hu.velocitySmooth ht') hper x₀
      change ν * G t ≤ dissipationDensity T ν x₀ u t
      rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht']
      exact mul_le_mul_of_nonneg_left h hν.le
    _ ≤ _ := hblock

/-- The recurrent soft union, restricted to its active dyadic shells. -/
noncomputable def periodicSoftUnionMask {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) (A L : ℝ) (z : PeriodicFramePhase) : ℝ :=
  if z.1 ∈ K then softUnionMask (H z.1) (fun i w => A * Real.exp (-(ρ z.1 i w / L))) z.2 else 0

/-- Smooth collar profiles with the stated scale derivative and variation
    bounds supply the mask and derivative hypotheses of the diffusion estimate. -/
theorem periodicSoftUnionMask_diffusion_data {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) {A L B J : ℝ} (hA : 0 ≤ A) (hL : 0 < L)
    (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hρ : ∀ k ∈ K, ∀ i ∈ H k, ∀ q : WaveVector, ContDiff ℝ ∞ (fun x : Space => ρ k i (torusPoint x, q)))
    (hgrad : ∀ k ∈ K, ∀ i ∈ H k, ∀ (j : Fin 3) (q : WaveVector) (x : Space),
      |fderiv ℝ (fun y : Space => ρ k i (torusPoint y, q)) x (basis j)| ≤ B * periodicDyadicScale k)
    (hvar : ∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
      ∀ i ∈ H k, ρ k i w - ρ k i z ≤ J * L) :
    let a := periodicSoftUnionMask K H ρ A L
    Measurable a ∧ (∀ z, 0 ≤ a z ∧ a z ≤ 1) ∧ (∀ k ∉ K, ∀ z, a (k, z) = 0) ∧
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        Real.sqrt (a (k, z)) ≤ Real.sqrt (Real.exp J) * Real.sqrt (a (k, w))) ∧
      ∃ M : ℝ, ∃ b : Fin 3 → PeriodicFramePhase → ℝ,
        (∀ j, Measurable (b j)) ∧ (∀ j z, |b j z| ≤ 1) ∧
        (∀ j, PeriodicMaskDerivative a (b j) j M) ∧ (∀ j k, k ∉ K → ∀ z, b j (k, z) = 0) ∧
        (∀ j z, |M * b j z| ≤ B / L * periodicDyadicScale z.1 * a z) := by
  intro a
  have hactive (k : ℤ) (hk : k ∈ K) (z : PacketTorus × WaveVector) :
      a (k, z) = softUnionMask (H k) (fun i w => A * Real.exp (-(ρ k i w / L))) z := if_pos hk
  have hzero (k : ℤ) (hk : k ∉ K) (z : PacketTorus × WaveVector) : a (k, z) = 0 := if_neg hk
  have hmeasρ (k : ℤ) (hk : k ∈ K) (i : ι) (hi : i ∈ H k) : Measurable (ρ k i) := by
    apply measurable_from_prod_countable_left
    intro q
    have hc : Continuous (fun y : PacketTorus => ρ k i (y, q)) :=
      isOpenQuotientMap_torusPoint.continuous_comp_iff.mp (show Continuous
        ((fun y : PacketTorus => ρ k i (y, q)) ∘ torusPoint) from (hρ k hk i hi q).continuous)
    exact hc.measurable
  have hmeas : Measurable a := by
    apply measurable_from_prod_countable_right
    intro k
    by_cases hk : k ∈ K
    · simp only [hactive k hk]
      exact measurable_softUnionMask _ _ fun i hi => measurable_const.mul
        (Real.continuous_exp.measurable.comp (((hmeasρ k hk i hi).div_const L).neg))
    · simp only [hzero k hk]
      exact measurable_const
  have h01 (z : PeriodicFramePhase) : 0 ≤ a z ∧ a z ≤ 1 := by
    rcases z with ⟨k, z⟩
    by_cases hk : k ∈ K
    · rw [hactive k hk]
      exact softUnionMask_bounds _ _ _ (fun _ _ => mul_nonneg hA (Real.exp_nonneg _))
    · rw [hzero k hk]
      exact ⟨le_rfl, zero_le_one⟩
  refine ⟨hmeas, h01, hzero, ?_, ?_⟩
  · intro k hk z w hd
    rw [hactive k hk, hactive k hk]
    exact sqrt_softUnionMask_le_of_profile_variation (H k) (ρ k) z w hA hL hJ (hvar k hk z w hd)
  let w (k : ℤ) := B / L * periodicDyadicScale k
  have hw (k : ℤ) : 0 ≤ w k := mul_nonneg (div_nonneg hB hL.le) (periodicDyadicScale_pos k).le
  apply exists_periodicMaskDerivative_of_smooth_lift K a (fun z => (h01 z).2) hzero w hw
  · intro k q
    by_cases hk : k ∈ K
    · simp only [hactive k hk]
      apply contDiff_softUnionMask
      intro i hi
      exact contDiff_const.mul (Real.contDiff_exp.comp (((hρ k hk i hi q).div_const L).neg))
    · simp only [hzero k hk]
      exact contDiff_const
  · intro j k q x
    by_cases hk : k ∈ K
    · simp only [hactive k hk]
      have h := abs_fderiv_softUnionMask_exp_le (H k) (fun i y => ρ k i (torusPoint y, q)) x (basis j)
        hA hL (mul_nonneg hB (periodicDyadicScale_pos k).le) (fun i hi => hρ k hk i hi q)
        (fun i hi => hgrad k hk i hi j q x)
      rw [show B * periodicDyadicScale k / L = w k by dsimp only [w]; ring] at h
      exact h
    · have hd : HasFDerivAt (fun _ : Space => (0 : ℝ)) (0 : Space →L[ℝ] ℝ) x := hasFDerivAt_const 0 x
      simp only [hzero k hk, hd.fderiv, ContinuousLinearMap.zero_apply, abs_zero, mul_zero, le_rfl]

/-- The soft-union energy estimate on a regular block, summed over velocity
    components. The physical Leray budget bounds the diffusion remainder by
    the initial energy, uniformly in the Fourier section and active shells. -/
theorem exists_integral_periodicSoftUnion_energy_le_initial {ι : Type*} :
    ∃ A₀ ≥ (0 : ℝ), ∀ N : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity} {pressure : Pressure},
      SolvesOn (before T) ν u₀ u pressure → 0 < ν → 0 ≤ r → r ≤ s → s < T →
      ∀ {L A B J : ℝ}, 1 ≤ L → 0 ≤ A → 0 ≤ B → 0 ≤ J →
      6 * B * (36 * (Real.sqrt (Real.exp J) * A₀) ^ 2 + 1) ≤ L →
      ∀ (K : Finset ℤ) (E : Finset WaveVector) (H : ℤ → Finset ι)
        (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (0 : WaveVector) ∉ E →
      (∀ k ∈ K, ∀ h ∈ H k, ∀ q : WaveVector, ContDiff ℝ ∞ (fun x : Space => ρ k h (torusPoint x, q))) →
      (∀ k ∈ K, ∀ h ∈ H k, ∀ (j : Fin 3) (q : WaveVector) (x : Space),
        |fderiv ℝ (fun y : Space => ρ k h (torusPoint y, q)) x (basis j)| ≤ B * periodicDyadicScale k) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        ∀ h ∈ H k, ρ k h w - ρ k h z ≤ J * L) →
      ∀ x₀ : Space,
      let a := periodicSoftUnionMask K H ρ A L
      ∃ (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
      let D := periodicSpectralDerivative E
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let P (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => fullProjectedConvection (c t) (c t) n i)
      (∑ i : Fin 3, ((⟪Q (F i s), F i s⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 +
        ν / 2 * (∫ t in r..s, ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re) +
        (∫ t in r..s, (⟪Q (P i t), F i t⟫_ℂ).re))) ≤
        ((108 * B * C ^ 2) / L ^ N) * (cellEnergy x₀ u₀ / 2) := by
  obtain ⟨A₀, hA₀, hEnergy⟩ := exists_integral_periodicDyadic_energy_le
  refine ⟨A₀, hA₀, fun N => ?_⟩
  obtain ⟨C, hC, hEnergy⟩ := hEnergy N
  refine ⟨C, hC, ?_⟩
  intro T ν r s u₀ u pressure hu hν hr hrs hs L A B J hL hA hB hJ habsorb K E H ρ hE hE₀ hρ hgrad hvar x₀ a
  have hLp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨ha, h01, haK, hnear, M, b, hb, hb₁, hd, hbK, hweight⟩ :=
    periodicSoftUnionMask_diffusion_data K H ρ hA hLp hB hJ hρ hgrad hvar
  have ha₁ (z : PeriodicFramePhase) : |a z| ≤ 1 := by rw [abs_of_nonneg (h01 z).1]; exact (h01 z).2
  refine ⟨ha, ha₁, ?_⟩
  intro c F D Q P
  let grad (i : Fin 3) (t : ℝ) := ∑ j : Fin 3, ‖D j (F i t)‖ ^ 2
  let tail := (108 * B * C ^ 2) / L ^ N
  have hi (i : Fin 3) := hEnergy hu hν hr hrs hs hL (Real.sqrt_nonneg _) hB habsorb K E a ha ha₁
    (fun z => (h01 z).1) hE hE₀ haK hnear (fun _ => M) b hb hb₁ hd hbK hweight i
  have hgradI (i : Fin 3) : IntervalIntegrable (grad i) volume r s := by
    have hf : ContinuousOn (F i) (Icc r s) := hu.continuousOn_periodicModeSection hr hs E i
    exact (continuousOn_finset_sum Finset.univ
      (fun j _ => (((D j).continuous.comp_continuousOn hf).norm.pow 2))).intervalIntegrable_of_Icc hrs
  have htail : 0 ≤ tail := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg _)) (pow_nonneg hLp.le _)
  calc
    _ ≤ ∑ i, (ν * tail) * (∫ t in r..s, grad i t) := Finset.sum_le_sum fun i _ => hi i
    _ = tail * (ν * (∫ t in r..s, ∑ i, grad i t)) := by
      rw [← Finset.mul_sum, ← intervalIntegral.integral_finset_sum (fun i _ => hgradI i)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hu.periodicSpectralGradient_budget hν hr hrs hs E x₀) htail

theorem SolvesOn.integral_periodicSoftUnion_energy_le_initial {ι : Type*} {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {pressure : Pressure} (hu : SolvesOn (before T) ν u₀ u pressure)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) :
    ∃ A₀ ≥ (0 : ℝ), ∀ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L A B J : ℝ}, 1 ≤ L → 0 ≤ A → 0 ≤ B → 0 ≤ J →
      6 * B * (36 * (Real.sqrt (Real.exp J) * A₀) ^ 2 + 1) ≤ L →
      ∀ (K : Finset ℤ) (E : Finset WaveVector) (H : ℤ → Finset ι)
        (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (0 : WaveVector) ∉ E →
      (∀ k ∈ K, ∀ h ∈ H k, ∀ q : WaveVector, ContDiff ℝ ∞ (fun x : Space => ρ k h (torusPoint x, q))) →
      (∀ k ∈ K, ∀ h ∈ H k, ∀ (j : Fin 3) (q : WaveVector) (x : Space),
        |fderiv ℝ (fun y : Space => ρ k h (torusPoint y, q)) x (basis j)| ≤ B * periodicDyadicScale k) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        ∀ h ∈ H k, ρ k h w - ρ k h z ≤ J * L) →
      ∀ x₀ : Space,
      let a := periodicSoftUnionMask K H ρ A L
      ∃ (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
      let D := periodicSpectralDerivative E
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let P (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => fullProjectedConvection (c t) (c t) n i)
      (∑ i : Fin 3, ((⟪Q (F i s), F i s⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 +
        ν / 2 * (∫ t in r..s, ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re) +
        (∫ t in r..s, (⟪Q (P i t), F i t⟫_ℂ).re))) ≤
        ((108 * B * C ^ 2) / L ^ N) * (cellEnergy x₀ u₀ / 2) := by
  obtain ⟨A₀, hA₀, hEnergy⟩ := exists_integral_periodicSoftUnion_energy_le_initial (ι := ι)
  refine ⟨A₀, hA₀, fun N => ?_⟩
  obtain ⟨C, hC, h⟩ := hEnergy N
  exact ⟨C, hC, h hu hν hr hrs hs⟩

end NavierStokes
