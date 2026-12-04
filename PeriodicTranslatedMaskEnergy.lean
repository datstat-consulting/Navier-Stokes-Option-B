import PeriodicDiffusionCommutator
import PeriodicAffineChartContinuation
import PeriodicConvectionSynthesis

/-!
# The localized energy in a translating periodic chart

Moving the packet centers by a common translation is equivalent to
pulling back the velocity coefficients by that translation. The two
forms give the same derivative after the constant transport is removed.
-/

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase

/-- Moving the hull centers preserves the paired soft-union construction. -/
theorem periodicTranslatedMask_pairedSoftUnion {ι : Type*} (x : PacketTorus)
    (K : Finset ℤ) (H : ℤ → Finset ι) (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) (A L : ℝ) :
    periodicTranslatedMask x (periodicPairedSoftUnionMask K H ρ A L) =
      periodicPairedSoftUnionMask K H (fun k i z => ρ k i (z.1 - x, z.2)) A L := rfl

/-- Translating the packet centers gives the same pairing as translating
    both Fourier sections to coordinates relative to the center. -/
theorem inner_periodicDyadicAmbientAntiWick_translate_synthesis
    (S : Finset WaveVector) (hS₀ : (0 : WaveVector) ∉ S)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (x : Space) (c d : WaveVector → ℂ) :
    let Q := periodicDyadicAmbientAntiWick a ha ha₁
    let y := torusPoint x
    let Qx := periodicDyadicAmbientAntiWick (periodicTranslatedMask y a)
      (measurable_periodicTranslatedMask y a ha) (abs_periodicTranslatedMask_le y a ha₁)
    ⟪Qx (periodicModeSynthesis S c), periodicModeSynthesis S d⟫_ℂ =
      ⟪Q (periodicModeSynthesis S (fun n => modeCharacter n x * c n)),
        periodicModeSynthesis S (fun n => modeCharacter n x * d n)⟫_ℂ := by
  intro Q y Qx
  have hentry {n m : WaveVector} (hn : n ∈ S) (hm : m ∈ S) :
      UnitAddTorus.mFourierCoeff (Qx (UnitAddTorus.mFourierBasis m)) n =
        modeCharacter (m - n) x * UnitAddTorus.mFourierCoeff (Q (UnitAddTorus.mFourierBasis m)) n := by
    rw [modeCharacter_eq_mFourier]
    exact mFourierCoeff_periodicAmbientAntiWick_translate
      (fun k => periodicGaussianWindow (periodicDyadicScale k)) periodicDyadicBandModes periodicDyadicBand
      (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) y a ha ha₁
      (ne_of_mem_of_not_mem hn hS₀) (ne_of_mem_of_not_mem hm hS₀)
  have hsum (P : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (u v : WaveVector → ℂ) :
      ⟪periodicModeSynthesis S v, P (periodicModeSynthesis S u)⟫_ℂ =
        ∑ n ∈ S, ∑ m ∈ S, (starRingEnd ℂ) (v n) * u m *
          UnitAddTorus.mFourierCoeff (P (UnitAddTorus.mFourierBasis m)) n := by
    unfold periodicModeSynthesis
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, ← mFourierCoeff_eq_inner_basis]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  apply (starRingEnd ℂ).injective
  rw [inner_conj_symm, inner_conj_symm, hsum, hsum]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
  rw [hentry hn hm, sub_eq_add_neg, modeCharacter_add, map_mul]
  have hneg : modeCharacter (-n) x = (starRingEnd ℂ) (modeCharacter n x) := by
    simp only [modeCharacter_eq_mFourier, UnitAddTorus.mFourier_neg]
  rw [hneg]
  ring

private theorem mFourierCoeff_periodicDyadicAmbientAntiWick_translate_synthesis
    (S : Finset WaveVector) (hS₀ : (0 : WaveVector) ∉ S)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (x : Space) (c : WaveVector → ℂ) {n : WaveVector} (hn : n ∈ S) :
    let Q := periodicDyadicAmbientAntiWick a ha ha₁
    let y := torusPoint x
    let Qx := periodicDyadicAmbientAntiWick (periodicTranslatedMask y a)
      (measurable_periodicTranslatedMask y a ha) (abs_periodicTranslatedMask_le y a ha₁)
    UnitAddTorus.mFourierCoeff (Qx (periodicModeSynthesis S c)) n =
      (starRingEnd ℂ) (modeCharacter n x) *
        UnitAddTorus.mFourierCoeff (Q (periodicModeSynthesis S (fun m => modeCharacter m x * c m))) n := by
  intro Q y Qx
  let d (m : WaveVector) : ℂ := if m = n then 1 else 0
  have hs (f : WaveVector → ℂ) :
      periodicModeSynthesis S (fun m => if m = n then f m else 0) = f n • UnitAddTorus.mFourierBasis n := by
    unfold periodicModeSynthesis
    rw [Finset.sum_eq_single_of_mem n hn]
    · simp
    · intro m _ hm
      simp only [if_neg hm, zero_smul]
  have hd : periodicModeSynthesis S d = UnitAddTorus.mFourierBasis n := by
    simpa only [one_smul, d] using hs (fun _ => 1)
  have hdx : periodicModeSynthesis S (fun m => modeCharacter m x * d m) =
      modeCharacter n x • UnitAddTorus.mFourierBasis n := by
    simpa only [d, mul_ite, mul_one, mul_zero] using hs (fun m => modeCharacter m x)
  have h := inner_periodicDyadicAmbientAntiWick_translate_synthesis S hS₀ a ha ha₁ x c d
  change ⟪Qx (periodicModeSynthesis S c), periodicModeSynthesis S d⟫_ℂ =
    ⟪Q (periodicModeSynthesis S (fun m => modeCharacter m x * c m)),
      periodicModeSynthesis S (fun m => modeCharacter m x * d m)⟫_ℂ at h
  rw [hd, hdx, inner_smul_right] at h
  simpa only [map_mul, inner_conj_symm, ← mFourierCoeff_eq_inner_basis] using congrArg (starRingEnd ℂ) h

/-- Translation preserves the norm of each retained Leray test mode. -/
theorem periodicDyadicLerayLocalizedModes_translate
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (x : Space) (c : WaveVector → ComplexVelocity) (n : WaveVector) :
    let y := torusPoint x
    periodicDyadicLerayLocalizedModes E (periodicTranslatedMask y a)
        (measurable_periodicTranslatedMask y a ha) (abs_periodicTranslatedMask_le y a ha₁) c n =
      (starRingEnd ℂ) (modeCharacter n x) • periodicDyadicLerayLocalizedModes E a ha ha₁
        (fun m => modeCharacter m x • c m) n := by
  intro y
  rw [periodicDyadicLerayLocalizedModes, periodicDyadicLerayLocalizedModes]
  split_ifs with hn
  · let q (j : Fin 3) := UnitAddTorus.mFourierCoeff
      (periodicDyadicAmbientAntiWick a ha ha₁ (periodicModeSynthesis E
        (fun m => lerayMode m (modeCharacter m x • c m) j))) n
    have he :
        (fun j => UnitAddTorus.mFourierCoeff
          (periodicDyadicAmbientAntiWick (periodicTranslatedMask y a)
            (measurable_periodicTranslatedMask y a ha) (abs_periodicTranslatedMask_le y a ha₁)
            (periodicModeSynthesis E (fun m => lerayMode m (c m) j))) n) =
          (starRingEnd ℂ) (modeCharacter n x) • q := by
      funext j
      have h := mFourierCoeff_periodicDyadicAmbientAntiWick_translate_synthesis E hE₀ a ha ha₁ x
        (fun m => lerayMode m (c m) j) hn
      have hq (m : WaveVector) : lerayMode m (modeCharacter m x • c m) j =
          modeCharacter m x * lerayMode m (c m) j :=
        congrFun ((periodicLerayModeLinear m).map_smul (modeCharacter m x) (c m)) j
      simp only [q, hq, Pi.smul_apply, smul_eq_mul]
      exact h
    rw [he]
    exact (periodicLerayModeLinear n).map_smul _ _
  · exact (smul_zero _).symm

set_option maxHeartbeats 850000 in
/-- The moving mask differentiates against the coefficient derivative
    with the translation generator added. Transport by the center
    velocity therefore cancels in this pairing. -/
theorem hasDerivWithinAt_translated_fourier_energy
    (S : Finset WaveVector) (hS₀ : (0 : WaveVector) ∉ S)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    {J : Set ℝ} {t : ℝ} {center : ℝ → Space} {b : Space}
    (hcenter : HasDerivWithinAt center b J t)
    {c : ℝ → WaveVector → ℂ} {d : WaveVector → ℂ}
    (hc : ∀ n ∈ S, HasDerivWithinAt (fun s => c s n) (d n - modePhase n b * c t n) J t) :
    let F (s : ℝ) := periodicModeSynthesis S (c s)
    let Q (s : ℝ) := periodicDyadicAmbientAntiWick (periodicTranslatedMask (torusPoint (center s)) a)
      (measurable_periodicTranslatedMask _ _ ha) (abs_periodicTranslatedMask_le _ _ ha₁)
    HasDerivWithinAt (fun s => (⟪Q s (F s), F s⟫_ℂ).re / 2)
      (⟪Q t (periodicModeSynthesis S d), F t⟫_ℂ).re J t := by
  intro F Q
  letI := periodicSignalL2_isScalarTower
  let Q₀ := periodicDyadicAmbientAntiWick a ha ha₁
  let Z (s : ℝ) := periodicModeSynthesis S (fun n => modeCharacter n (center s) * c s n)
  let Z' := periodicModeSynthesis S (fun n => modeCharacter n (center t) * d n)
  have hZ : HasDerivWithinAt Z Z' J t := by
    unfold Z Z' periodicModeSynthesis
    apply HasDerivWithinAt.fun_sum
    intro n hn
    have hχ : HasDerivWithinAt (fun s => modeCharacter n (center s))
        (modeCharacter n (center t) * modePhase n b) J t :=
      (hasFDerivAt_modeCharacter n (center t)).comp_hasDerivWithinAt t hcenter
    have h := hχ.mul (hc n hn)
    have he : modeCharacter n (center t) * modePhase n b * c t n +
      modeCharacter n (center t) * (d n - modePhase n b * c t n) =
        modeCharacter n (center t) * d n := by ring
    rw [he] at h
    exact h.smul_const (UnitAddTorus.mFourierBasis n)
  have hQ₀ : Q₀.adjoint = Q₀ := periodicAmbientAntiWick_adjoint_eq _ _ _ _ _ a ha ha₁
  have h := hasDerivWithinAt_static_quadratic_half Q₀ hQ₀ hZ
  have hF (s : ℝ) : ⟪Q s (F s), F s⟫_ℂ = ⟪Q₀ (Z s), Z s⟫_ℂ :=
    inner_periodicDyadicAmbientAntiWick_translate_synthesis S hS₀ a ha ha₁ (center s) (c s) (c s)
  have hD : ⟪Q t (periodicModeSynthesis S d), F t⟫_ℂ = ⟪Q₀ Z', Z t⟫_ℂ :=
    inner_periodicDyadicAmbientAntiWick_translate_synthesis S hS₀ a ha ha₁ (center t) d (c t)
  simpa only [← hF, ← hD] using h

/-- The Fourier field of a constant velocity. -/
def constantVelocityModes (b : Space) (n : WaveVector) : ComplexVelocity :=
  if n = 0 then fun i => (b i : ℂ) else 0

private theorem fullProjectedConvection_sub_constant_left (c : WaveVector → ComplexVelocity)
    (hc : Summable (fun n => ‖c n‖)) (hsol : ∀ n, waveDot n (c n) = 0) (b : Space) (n : WaveVector) :
    fullProjectedConvection (c - constantVelocityModes b) c n =
      fullProjectedConvection c c n - modePhase n b • c n := by
  let A := constantVelocityModes b
  have hA : Summable (fun k => ‖A k‖) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => by
      have hk' : k ≠ 0 := fun h => hk (Finset.mem_singleton.mpr h)
      simp [A, constantVelocityModes, hk']
  have hsum :
      (∑' k, convectionSummand n (c - A) c k) =
        (∑' k, convectionSummand n c c k) - waveDot n (fun i => (b i : ℂ)) • c n := by
    have hterm (k : WaveVector) :
        convectionSummand n (c - A) c k = convectionSummand n c c k - convectionSummand n A c k := by
      simp only [convectionSummand, Pi.sub_apply, waveDot_sub_value, sub_smul]
    have hs : (∑' k, convectionSummand n A c k) = waveDot n (fun i => (b i : ℂ)) • c n := by
      rw [tsum_eq_single 0]
      · simp [convectionSummand, A, constantVelocityModes]
      · intro k hk
        simp [convectionSummand, A, constantVelocityModes, hk]
    simp_rw [hterm]
    rw [(summable_norm_convectionSummand hc hc n).of_norm.tsum_sub (summable_norm_convectionSummand hA hc n).of_norm, hs]
  have hphase : frequencyUnit * waveDot n (fun i => (b i : ℂ)) = modePhase n b := by
    rw [modePhase_apply]
    change frequencyUnit * (∑ i : Fin 3, (n i : ℂ) * (b i : ℂ)) =
      ∑ i : Fin 3, (b i : ℂ) * (frequencyUnit * (n i : ℂ))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold fullProjectedConvection
  rw [hsum, smul_sub, smul_smul, hphase]
  change periodicLerayModeLinear n (_ - _) = periodicLerayModeLinear n _ - _
  simp only [map_sub, map_smul]
  change _ - modePhase n b • lerayMode n (c n) = _
  rw [lerayMode_of_solenoidal (hsol n)]

set_option maxHeartbeats 1000000 in
/-- For the actual periodic flow in the translated mask, convection
    uses the velocity relative to the low-frequency velocity at the
    center. The diffusion terms use the same translated mask. -/
theorem SolvesOn.hasDerivWithinAt_lowFrequency_translated_mask_energy {T ν t M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (ht : t ∈ Ico 0 T)
    (S : Finset WaveVector) (hS₀ : (0 : WaveVector) ∉ S)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    {J : Set ℝ} (hJ : J ⊆ Ici t) (center : ℝ → Space)
    (hcenter : HasDerivWithinAt center
      (periodicLowFrequencyVelocity M (fun x => u (x, t)) (center t)) J t)
    (i : Fin 3) :
    let c (s : ℝ) := velocityFourierCoeff (fun x => u (x, s))
    let b := periodicLowFrequencyVelocity M (fun x => u (x, t)) (center t)
    let F (s : ℝ) := periodicModeSynthesis S (fun n => c s n i)
    let Q (s : ℝ) := periodicDyadicAmbientAntiWick (periodicTranslatedMask (torusPoint (center s)) a)
      (measurable_periodicTranslatedMask _ _ ha) (abs_periodicTranslatedMask_le _ _ ha₁)
    let D := periodicSpectralDerivative S
    let B := periodicModeSynthesis S (fun n => fullProjectedConvection (c t - constantVelocityModes b) (c t) n i)
    HasDerivWithinAt (fun s => (⟪Q s (F s), F s⟫_ℂ).re / 2)
      (-ν * (∑ j, (⟪Q t (D j (F t)), D j (F t)⟫_ℂ).re) -
        ν * (∑ j, (⟪D j (Q t (F t)) - Q t (D j (F t)), D j (F t)⟫_ℂ).re) -
        (⟪Q t B, F t⟫_ℂ).re) J t := by
  intro c b F Q D B
  let d (n : WaveVector) := fourierRhs ν (c t) n i + modePhase n b * c t n i
  have hc (n : WaveVector) (_ : n ∈ S) :
      HasDerivWithinAt (fun s => c s n i) (d n - modePhase n b * c t n i) J t := by
    let proj : ComplexVelocity →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have h := proj.hasFDerivAt.comp_hasDerivWithinAt t ((hu.hasDerivWithinAt_velocityFourierCoeff hν ht n).mono hJ)
    simpa only [proj, ContinuousLinearMap.proj_apply, d, add_sub_cancel_right] using h
  have h := hasDerivWithinAt_translated_fourier_energy S hS₀ a ha ha₁ hcenter hc
  have htSmooth := hu.smoothPeriodicSolenoidal_slice ht
  have hmass : Summable (fun n => ‖c t n‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff htSmooth 0
  have hsol (n : WaveVector) : waveDot n (c t n) = 0 := velocityFourierCoeff_solenoidal htSmooth n
  have hF : periodicModeSynthesis S d = (ν : ℂ) • (∑ j, D j (D j (F t))) - B := by
    change _ = (ν : ℂ) • (∑ j, periodicSpectralDerivative S j
      (periodicSpectralDerivative S j (periodicModeSynthesis S (fun n => c t n i)))) - B
    rw [periodicSpectralLaplacian_synthesis]
    simp only [B, periodicModeSynthesis, Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← mul_smul, ← sub_smul]
    congr 1
    simp only [d, fourierRhs, viscousRate, fullProjectedConvection_sub_constant_left (c t) hmass hsol b n,
      Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hQ : (Q t).adjoint = Q t := periodicAmbientAntiWick_adjoint_eq _ _ _ _ _ _ _ _
  change HasDerivWithinAt (fun s => (⟪Q s (F s), F s⟫_ℂ).re / 2)
    (⟪Q t (periodicModeSynthesis S d), F t⟫_ℂ).re J t at h
  rw [hF] at h
  convert h using 1
  simp only [map_sub, map_smul, map_sum, inner_sub_left, inner_smul_left, Complex.conj_ofReal, sum_inner,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  simp_rw [fun j => re_inner_static_diffusion (Q t) (D j) hQ (periodicSpectralDerivative_skew S j) (F t)]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, inner_sub_left, Complex.sub_re]
  ring

set_option maxHeartbeats 1200000 in
/-- The translating energy balance integrates over a complete regular
    window. The mask is only assumed measurable in phase. -/
theorem SolvesOn.integral_lowFrequency_translated_mask_energy {T ν r s M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (S : Finset WaveVector) (hS₀ : (0 : WaveVector) ∉ S)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (center : ℝ → Space)
    (hcenter : ∀ t ∈ Icc r s, HasDerivWithinAt center
      (periodicLowFrequencyVelocity M (fun x => u (x, t)) (center t)) (Icc r s) t)
    (i : Fin 3) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let b (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, t)) (center t)
    let F (t : ℝ) := periodicModeSynthesis S (fun n => c t n i)
    let G (t : ℝ) := periodicModeSynthesis S (fun n =>
      -fullProjectedConvection (c t - constantVelocityModes (b t)) (c t) n i -
        (viscousRate ν n : ℂ) * c t n i)
    let Q (t : ℝ) := periodicDyadicAmbientAntiWick (periodicTranslatedMask (torusPoint (center t)) a)
      (measurable_periodicTranslatedMask _ _ ha) (abs_periodicTranslatedMask_le _ _ ha₁)
    (∫ t in r..s, (⟪Q t (G t), F t⟫_ℂ).re) =
      (⟪Q s (F s), F s⟫_ℂ).re / 2 - (⟪Q r (F r), F r⟫_ℂ).re / 2 := by
  intro c b F G Q
  let I := Icc r s
  let Q₀ := periodicDyadicAmbientAntiWick a ha ha₁
  let d (t : ℝ) (n : WaveVector) :=
    -fullProjectedConvection (c t - constantVelocityModes (b t)) (c t) n i -
      (viscousRate ν n : ℂ) * c t n i
  have hsub : I ⊆ Icc 0 s := Icc_subset_Icc_left hr
  have htI (t : ℝ) (ht : t ∈ I) : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
  have hd (t : ℝ) (ht : t ∈ I) (n : WaveVector) :
      d t n = fourierRhs ν (c t) n i + modePhase n (b t) * c t n i := by
    have htSmooth := hu.smoothPeriodicSolenoidal_slice (htI t ht)
    have hmass : Summable (fun n => ‖c t n‖) := by
      simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff htSmooth 0
    have hsol (n : WaveVector) : waveDot n (c t n) = 0 := velocityFourierCoeff_solenoidal htSmooth n
    simp only [d, fullProjectedConvection_sub_constant_left (c t) hmass hsol (b t) n, fourierRhs,
      Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc 0 s) :=
    hu.continuousOn_velocityFourierCoeff hs n
  have hc' (n : WaveVector) (j : Fin 3) : ContinuousOn (fun t => c t n j) I :=
    (continuous_apply j).comp_continuousOn ((hc n).mono hsub)
  have hctr : ContinuousOn center I := fun t ht => (hcenter t ht).continuousWithinAt
  have hχ (n : WaveVector) : ContinuousOn (fun t => modeCharacter n (center t)) I :=
    (smooth_modeCharacter n).continuous.comp_continuousOn hctr
  have hb : ContinuousOn b I := by
    apply continuousOn_pi.mpr
    intro j
    exact Complex.continuous_re.comp_continuousOn (continuousOn_finset_sum (annularCutoffModes M)
      fun n _ => (hc' n j).mul (hχ n))
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hd' (n : WaveVector) : ContinuousOn (fun t => d t n) I := by
    apply ContinuousOn.congr _ (fun t ht => hd t ht n)
    exact (((continuous_apply i).comp_continuousOn (continuousOn_fourierRhs hdec hc ν n)).mono hsub).add
      (((modePhase n).continuous.comp_continuousOn hb).mul (hc' n i))
  let X (t : ℝ) := periodicModeSynthesis S (fun n => modeCharacter n (center t) * c t n i)
  let Y (t : ℝ) := periodicModeSynthesis S (fun n => modeCharacter n (center t) * d t n)
  have hX : ContinuousOn X I := continuousOn_finset_sum S fun n _ =>
    ((hχ n).mul (hc' n i)).smul continuousOn_const
  have hY : ContinuousOn Y I := continuousOn_finset_sum S fun n _ =>
    ((hχ n).mul (hd' n)).smul continuousOn_const
  have hFX (t : ℝ) : ⟪Q t (F t), F t⟫_ℂ = ⟪Q₀ (X t), X t⟫_ℂ :=
    inner_periodicDyadicAmbientAntiWick_translate_synthesis S hS₀ a ha ha₁ (center t) _ _
  have hGY (t : ℝ) : ⟪Q t (G t), F t⟫_ℂ = ⟪Q₀ (Y t), X t⟫_ℂ :=
    inner_periodicDyadicAmbientAntiWick_translate_synthesis S hS₀ a ha ha₁ (center t) _ _
  have hE : ContinuousOn (fun t => (⟪Q t (F t), F t⟫_ℂ).re / 2) I := by
    simp_rw [hFX]
    exact (Complex.continuous_re.comp_continuousOn ((Q₀.continuous.comp_continuousOn hX).inner hX)).div_const _
  have hG : ContinuousOn (fun t => (⟪Q t (G t), F t⟫_ℂ).re) I := by
    simp_rw [hGY]
    exact Complex.continuous_re.comp_continuousOn ((Q₀.continuous.comp_continuousOn hY).inner hX)
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (by simpa only [I, uIcc_of_le hrs] using hE) ?_
    (hG.intervalIntegrable_of_Icc hrs)
  intro t ht
  have ht' : t ∈ Ioo r s := by simpa only [min_eq_left hrs, max_eq_right hrs] using ht
  have ht'' : t ∈ I := ⟨ht'.1.le, ht'.2.le⟩
  have hctr' : HasDerivWithinAt center (b t) (Ioi t) t :=
    ((hcenter t ht'').hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)).hasDerivWithinAt
  have hmode (n : WaveVector) (_ : n ∈ S) :
      HasDerivWithinAt (fun q => c q n i) (d t n - modePhase n (b t) * c t n i) (Ioi t) t := by
    let proj : ComplexVelocity →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have h := proj.hasFDerivAt.comp_hasDerivWithinAt t
      ((hu.hasDerivWithinAt_velocityFourierCoeff hν (htI t ht'') n).mono Ioi_subset_Ici_self)
    rw [hd t ht'' n, add_sub_cancel_right]
    exact h
  exact hasDerivWithinAt_translated_fourier_energy S hS₀ a ha ha₁ hctr' hmode

/-- A single low-frequency center can be used throughout any regular
    physical time window, independently of the mask and Fourier section. -/
theorem SolvesOn.exists_periodicLowFrequency_center_on_window {T ν r s M : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (x₀ : Space) :
    ∃ center : ℝ → Space, center r = x₀ ∧
      ∀ t ∈ Icc r s, HasDerivWithinAt center
        (periodicLowFrequencyVelocity M (fun x => u (x, t)) (center t)) (Icc r s) t := by
  have hclock : MapsTo (physicalTime (1 : ℝˣ) 0) (Icc r s) (Ico 0 T) := by
    intro t ht
    simpa [physicalTime] using (show t ∈ Ico 0 T from ⟨hr.trans ht.1, ht.2.trans_lt hs⟩)
  obtain ⟨center, F, hctr, _, hchart, _⟩ :=
    hu.exists_periodicLowFrequency_affineChart_on_window hν hM hrs (1 : ℝˣ) hclock x₀
  refine ⟨center, hctr, fun t ht => ?_⟩
  simpa [physicalTime] using (hchart t ht).1

end NavierStokes
