import PeriodicHighInputConvection
import PeriodicFloorBlockEnergy

/-!
# Root-scale payment from the high input part of a transition cell

Keep the output on the prescribed recurrent shell range. The high input
part of the actual cell selector then spends the two gradient weights of
the localized and residual velocities.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

/-- The high input contribution of a signed transition cell on the retained
    output shells. The mask, its residual, and the cell selector are the
    ones in the unsplit running work. -/
noncomputable def periodicHighInputTransitionCellRun (r L : ℝ) (S O : Finset ℕ) (cut : ℕ)
    (f v : ℝ → Fin 3 → PeriodicMeanZeroL2) (core exterior : Set Phase)
    (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior) (i : CellLabel) (q : ℝ) : ℝ :=
  ∫ t in r..q, (periodicHighInputAnalysisBox S O cut (periodicMixedConvectionSignals (f t) (v t) i.1)
    (fun a b c => (periodicTransitionCell L core exterior hcore hexterior i a b c).indicator (fun _ => 1))).re

private theorem sum_shellGradient_le_fourier (S : Finset ℕ) (E : Finset WaveVector) (c : WaveVector → ℂ) :
    (∑ k ∈ S, ((2 : ℝ) ^ k * ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis E c)‖) ^ 2) ≤
      ∑ n ∈ E, (frequencyMagnitude n * ‖c n‖) ^ 2 := by
  let embed : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  simpa only [Finset.sum_map, embed, Function.Embedding.coeFn_mk, periodicDyadicScale, zpow_natCast, pow_one]
    using sum_periodicDyadicWeightedCoefficient_norm_sq_le (S.map embed) E c 1

set_option maxHeartbeats 1700000 in
private theorem SolvesOn.mixedConvectionSignals_shellGradient_bound {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (K : Finset ℤ) (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (base : Space) (second : Bool) :
    let w (x : Space) := u (x, t)
    let c := velocityFourierCoeff w
    let f := periodicSolenoidalSectionSignal E hE₀ c
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
    let U := periodicMixedConvectionSignals f v second
    ∀ slot j : Fin 3, (∑ k ∈ S, ((2 : ℝ) ^ k * ‖periodicDyadicUnmaskedShellCoefficients k (U slot j)‖) ^ 2) ≤
      34 * cellIntegral base (gradientSquared w) := by
  intro w c f v U
  let m := periodicDyadicLerayLocalizedModes E a ha ha₁ c
  let G := cellIntegral base (gradientSquared w)
  let energy (c : WaveVector → ComplexVelocity) := ∑ n ∈ E, ∑ j : Fin 3, (frequencyMagnitude n * ‖c n j‖) ^ 2
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hG : 0 ≤ G := integral_nonneg (gradientSquared_nonneg w)
  have hraw : energy c ≤ G := by
    have hsum := frequency_sq_mul_velocityModeEnergy_hasSum hw.1 hw.2.1 base
    simpa only [energy, c, velocityModeEnergy, mul_pow, Finset.mul_sum] using
      (hsum.summable.sum_le_tsum E (fun n _ => mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg w n))).trans_eq hsum.tsum_eq
  have hloc : energy m ≤ 16 * G := by
    have h := sum_periodicLerayLocalizedModes_gradient_le_input K E hE₀ a ha ha₁ haK c
      (fun n _ => lerayMode_of_solenoidal (velocityFourierCoeff_solenoidal hw n))
    have hm : energy m ≤ 16 * energy c := by
      simpa only [energy, m, mul_pow, Finset.mul_sum] using h
    exact hm.trans (mul_le_mul_of_nonneg_left hraw (by norm_num))
  have hsub : energy (c - m) ≤ 34 * G := by
    have hcomponent (n : WaveVector) (j : Fin 3) : (frequencyMagnitude n * ‖(c - m) n j‖) ^ 2 ≤
        2 * (frequencyMagnitude n * ‖c n j‖) ^ 2 + 2 * (frequencyMagnitude n * ‖m n j‖) ^ 2 := by
      have hn := frequencyMagnitude_nonneg n
      have h := mul_le_mul_of_nonneg_left (norm_sub_le (c n j) (m n j)) hn
      rw [mul_add] at h
      change (frequencyMagnitude n * ‖c n j - m n j‖) ^ 2 ≤ _
      have hdiff := sq_nonneg (frequencyMagnitude n * ‖c n j‖ - frequencyMagnitude n * ‖m n j‖)
      apply (pow_le_pow_left₀ (by positivity) h 2).trans
      nlinarith only [hdiff]
    calc
      _ ≤ ∑ n ∈ E, ∑ j : Fin 3,
          (2 * (frequencyMagnitude n * ‖c n j‖) ^ 2 + 2 * (frequencyMagnitude n * ‖m n j‖) ^ 2) :=
        Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun j _ => hcomponent n j
      _ = 2 * energy c + 2 * energy m := by simp only [energy, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith only [hraw, hloc]
  have hcover (modes : WaveVector → ComplexVelocity) (i : Fin 3) :
      (∑ k ∈ S, ((2 : ℝ) ^ k * ‖periodicDyadicUnmaskedShellCoefficients k
        (periodicModeSynthesis E (fun n => modes n i))‖) ^ 2) ≤ energy modes :=
    (sum_shellGradient_le_fourier S E _).trans
      (Finset.sum_le_sum fun n _ => Finset.single_le_sum (fun j _ => sq_nonneg (frequencyMagnitude n * ‖modes n j‖)) (Finset.mem_univ i))
  have hf (i : Fin 3) : (f i : PeriodicSignalL2) = periodicModeSynthesis E (fun n => c n i) := by
    change periodicModeSynthesis E (fun n => lerayMode n (c n) i) = _
    unfold periodicModeSynthesis
    refine Finset.sum_congr rfl fun n _ => ?_
    have hleray : lerayMode n (c n) = c n := lerayMode_of_solenoidal (velocityFourierCoeff_solenoidal hw n)
    simp only [hleray]
  have hv (i : Fin 3) : (v i : PeriodicSignalL2) = periodicModeSynthesis E (fun n => m n i) := rfl
  have hd (i : Fin 3) : ((f i - v i : PeriodicMeanZeroL2) : PeriodicSignalL2) =
      periodicModeSynthesis E (fun n => (c - m) n i) := by
    change (f i : PeriodicSignalL2) - (v i : PeriodicSignalL2) = _
    rw [hf i, hv i]
    simp only [periodicModeSynthesis, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  let shellEnergy (g : PeriodicMeanZeroL2) :=
    ∑ k ∈ S, ((2 : ℝ) ^ k * ‖periodicDyadicUnmaskedShellCoefficients k g‖) ^ 2
  have hF (j : Fin 3) : shellEnergy (f j) ≤ 34 * G := by
    simpa only [shellEnergy, hf j] using (hcover c j).trans
      (hraw.trans (by linarith only [hG] : G ≤ 34 * G))
  have hV (j : Fin 3) : shellEnergy (v j) ≤ 34 * G := by
    simpa only [shellEnergy, hv j] using (hcover m j).trans
      (hloc.trans (by linarith only [hG] : 16 * G ≤ 34 * G))
  have hR (j : Fin 3) : shellEnergy (f j - v j) ≤ 34 * G := by
    simpa only [shellEnergy, hd j] using (hcover (c - m) j).trans hsub
  intro slot j
  change shellEnergy (U slot j) ≤ 34 * G
  cases second
  · fin_cases slot
    · exact hR j
    · exact hF j
    · exact hV j
  · fin_cases slot
    · exact hV j
    · exact hR j
    · exact hV j

set_option maxHeartbeats 2200000 in
/-- A bounded measurable selector on the high input terms pays a
    root-independent amount when the root-scale output has capped energy. -/
theorem SolvesOn.exists_highInputConvection_payment {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {r q scale B A d : ℝ}, 0 ≤ r → r ≤ q → q < T → 0 < scale → 0 < B → 0 < A →
      ∀ (K : Finset ℤ) (S O : Finset ℕ) (cut : ℕ), O ⊆ S → scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut →
      (∀ c ∈ O, c ≤ cut ∧ (2 : ℝ) ^ c ≤ B * scale) →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (second : Bool) (base : Space) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ j k l, Measurable (w j k l)) → (∀ j k l z, ‖w j k l z‖ ≤ 1) →
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      (∀ t ∈ Icc r q, scale * (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2) →
      d ≤ scale * |∫ t in r..q, (periodicHighInputAnalysisBox S O cut (periodicMixedConvectionSignals (f t) (v t) second) w).re| →
      ν * d / (C * (B ^ 2 * Real.sqrt B) * A) ≤ (dissipationMeasure T ν base u (Ioc r q)).toReal := by
  obtain ⟨C₀, hC₀, hNorm⟩ := norm_periodicHighInputAnalysisBox_le
  let C := 34 * C₀ + 1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro r q scale B A d hr hrq hq hscale hB hA K S O cut hOS hcut hO E hE₀ a ha ha₁ ha₀ haK second base w hw hw₁
    c f v Q hcap hcharge
  let w' (j k l : ℕ) (z : PacketTriple) := if l ∈ O ∧ cut + 2 < max j k then w j k l z else 0
  let R (t : ℝ) := periodicHighInputAnalysisBox S O cut (periodicMixedConvectionSignals (f t) (v t) second) w
  let P := C * (B ^ 2 * Real.sqrt B) * A
  have hP : 0 < P := by dsimp only [P, C]; positivity
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
  have hf := continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc
  have hR : ContinuousOn R (Icc r q) := by
    simp_rw [R, periodicHighInputAnalysisBox_eq_analysisSum hOS]
    apply continuousOn_periodicDyadicConvectionAnalysisSum S _
      (continuousOn_periodicMixedConvectionSignals f v hf hv second) w'
    · intro j k l
      dsimp only [w']
      split_ifs
      · exact hw j k l
      · exact measurable_const
    · intro j k l z
      dsimp only [w']
      split_ifs
      · exact hw₁ j k l z
      · simp
  have hρ : scale ^ 3 * ((2 : ℝ) ^ cut)⁻¹ ^ 2 ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (div_le_one (by positivity)).mpr
    have h := pow_le_pow_left₀ (mul_nonneg hscale.le (Real.sqrt_nonneg _)) hcut 2
    rw [mul_pow, Real.sq_sqrt hscale.le] at h
    simpa only [pow_succ] using h
  have hpoint (t : ℝ) (ht : t ∈ Icc r q) : scale * |(R t).re| ≤ P / ν * dissipationDensity T ν base u t := by
    have ht' : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hq⟩
    let G := cellIntegral base (gradientSquared (fun x => u (x, t)))
    let D := Real.sqrt (34 * G)
    let V := A / Real.sqrt scale
    have hG : 0 ≤ G := integral_nonneg (gradientSquared_nonneg _)
    have hD : D ^ 2 = 34 * G := Real.sq_sqrt (by positivity)
    have hgrad := hu.mixedConvectionSignals_shellGradient_bound ht' K S E hE₀ a ha ha₁ haK base second
    have hVsq (j : Fin 3) : ‖v t j‖ ^ 2 ≤ V ^ 2 := by
      have hcap' : (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2 / scale :=
        (le_div_iff₀ hscale).mpr (by simpa only [mul_comm] using hcap t ht)
      have hsum := (sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic E hE₀ a ha ha₁ ha₀ (c t)).trans hcap'
      have hVeq : V ^ 2 = A ^ 2 / scale := by dsimp only [V]; rw [div_pow, Real.sq_sqrt hscale.le]
      rw [hVeq]
      exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖v t k‖) (Finset.mem_univ j)).trans hsum
    have hout (j : Fin 3) (k : ℕ) (hk : k ∈ O) :
        ‖periodicDyadicUnmaskedShellCoefficients k (periodicMixedConvectionSignals (f t) (v t) second 2 j)‖ ≤ V := by
      have hslot : periodicMixedConvectionSignals (f t) (v t) second 2 = v t := by
        cases second <;> rfl
      rw [hslot]
      have hshell : ‖periodicDyadicUnmaskedShellCoefficients k (v t j)‖ ^ 2 ≤ ‖v t j‖ ^ 2 := by
        simpa only [Finset.sum_singleton] using sum_unmaskedShell_norm_sq_le {k} (v t j)
      exact le_of_sq_le_sq (hshell.trans (hVsq j)) (by dsimp only [V]; positivity)
    have hhigh : ‖R t‖ ≤ C₀ * ((B * scale) ^ 2 * Real.sqrt (B * scale)) * ((2 : ℝ) ^ cut)⁻¹ ^ 2 * D * D * V :=
      hNorm S O cut (mul_nonneg hB.le hscale.le) hO _ w hw₁ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by dsimp only [V]; positivity)
        (fun j => (hgrad 0 j).trans_eq hD.symm) (fun j => (hgrad 1 j).trans_eq hD.symm) hout
    rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht']
    have hscaleSqrt : Real.sqrt scale ≠ 0 := (Real.sqrt_pos.mpr hscale).ne'
    calc
      _ ≤ scale * (C₀ * ((B * scale) ^ 2 * Real.sqrt (B * scale)) * ((2 : ℝ) ^ cut)⁻¹ ^ 2 * D * D * V) :=
        mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hhigh) hscale.le
      _ = (34 * C₀) * (B ^ 2 * Real.sqrt B) * A * G * (scale ^ 3 * ((2 : ℝ) ^ cut)⁻¹ ^ 2) := by
        rw [Real.sqrt_mul hB.le]
        rw [show C₀ * ((B * scale) ^ 2 * (Real.sqrt B * Real.sqrt scale)) * ((2 : ℝ) ^ cut)⁻¹ ^ 2 * D * D * V =
          C₀ * ((B * scale) ^ 2 * (Real.sqrt B * Real.sqrt scale)) * ((2 : ℝ) ^ cut)⁻¹ ^ 2 * D ^ 2 * V by ring, hD]
        dsimp only [V]
        field_simp [hscaleSqrt]
      _ ≤ (34 * C₀) * (B ^ 2 * Real.sqrt B) * A * G := mul_le_of_le_one_right (by positivity) hρ
      _ ≤ P * G := by
        apply mul_le_mul_of_nonneg_right _ hG
        dsimp only [P, C]
        gcongr
        linarith
      _ = _ := by change P * G = P / ν * (ν * G); field_simp [hν.ne']
  have hdiss := (intervalIntegrable_iff_integrableOn_Ioc_of_le hrq).mpr
    ((dissipationDensity_integrableOn (ν := ν) hu.velocitySmooth hq base).mono_set
      (show Ioc r q ⊆ Icc 0 q from fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩))
  have hwork : scale * |∫ t in r..q, (R t).re| ≤ (P / ν) * (dissipationMeasure T ν base u (Ioc r q)).toReal := by
    have hreal := Complex.continuous_re.comp_continuousOn hR
    calc
      _ ≤ scale * ∫ t in r..q, |(R t).re| := mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm (f := fun t => (R t).re) hrq)) hscale.le
      _ = ∫ t in r..q, scale * |(R t).re| := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ t in r..q, (P / ν) * dissipationDensity T ν base u t := intervalIntegral.integral_mono_on hrq
        ((hreal.abs.const_mul scale).intervalIntegrable_of_Icc hrq) (hdiss.const_mul _) hpoint
      _ = _ := by rw [intervalIntegral.integral_const_mul, dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrq hq]
  have h := mul_le_mul_of_nonneg_left (hcharge.trans hwork) hν.le
  apply (div_le_iff₀ hP).mpr
  convert h using 1
  field_simp [hν.ne']

set_option maxHeartbeats 2300000 in
/-- The high-input payment is uniform over the output shell list when the
    cutoff rises with the output. The receiver bound uses the same mask. -/
theorem SolvesOn.exists_outputDependentHighInput_payment {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {r q scale A d : ℝ}, 0 ≤ r → r ≤ q → q < T → 0 < scale → 0 < A →
      ∀ (K : Finset ℤ) (S : Finset ℕ) {root cut : ℕ}, root ≤ cut → (2 : ℝ) ^ root ≤ 2 * scale →
      scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (second : Bool) (base : Space) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ j k l, Measurable (w j k l)) → (∀ j k l z, ‖w j k l z‖ ≤ 1) →
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      (∀ t ∈ Icc r q, scale * (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2) →
      d ≤ scale * |∫ t in r..q, (periodicDyadicConvectionAnalysisSum S
        (periodicMixedConvectionSignals (f t) (v t) second)
        (fun j k l z => if periodicInputCutoffAtOutput root cut l + 2 < max j k then w j k l z else 0)).re| →
      ν * d / (C * A) ≤ (dissipationMeasure T ν base u (Ioc r q)).toReal := by
  obtain ⟨C₀, hC₀, hnorm⟩ := norm_periodicOutputDependentHighInputAnalysis_le
  let C := 272 * C₀ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r q scale A d hr hrq hq hscale hA K S root cut hroot hfrequency hcut E hE₀ a ha ha₁ ha₀ haK second base
    w hw hW c f v Q hcap hcharge
  let select (j k l : ℕ) (z : PacketTriple) := if periodicInputCutoffAtOutput root cut l + 2 < max j k then w j k l z else 0
  let R (t : ℝ) := periodicDyadicConvectionAnalysisSum S (periodicMixedConvectionSignals (f t) (v t) second) select
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
  have hf := continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc
  have hR : ContinuousOn R (Icc r q) := by
    apply continuousOn_periodicDyadicConvectionAnalysisSum S _
      (continuousOn_periodicMixedConvectionSignals f v hf hv second) select
    · intro j k l
      dsimp only [select]
      split_ifs
      · exact hw j k l
      · exact measurable_const
    · intro j k l z
      dsimp only [select]
      split_ifs
      · exact hW j k l z
      · simp
  have hρ : scale ^ 3 * ((2 : ℝ) ^ cut)⁻¹ ^ 2 ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv]
    apply (div_le_one (by positivity)).mpr
    have h := pow_le_pow_left₀ (mul_nonneg hscale.le (Real.sqrt_nonneg _)) hcut 2
    rw [mul_pow, Real.sq_sqrt hscale.le] at h
    simpa only [pow_succ] using h
  have houtput : ((2 : ℝ) ^ root) ^ 2 * Real.sqrt ((2 : ℝ) ^ root) ≤ 8 * (scale ^ 2 * Real.sqrt scale) := by
    calc
      _ ≤ (2 * scale) ^ 2 * Real.sqrt (2 * scale) := mul_le_mul
        (pow_le_pow_left₀ (by positivity) hfrequency 2) (Real.sqrt_le_sqrt hfrequency) (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt 2) * (4 * scale ^ 2 * Real.sqrt scale) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      _ ≤ 2 * (4 * scale ^ 2 * Real.sqrt scale) := mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)) (by positivity)
      _ = _ := by ring
  have hpoint (t : ℝ) (ht : t ∈ Icc r q) : scale * |(R t).re| ≤ (C * A / ν) * dissipationDensity T ν base u t := by
    have ht' : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hq⟩
    let G := cellIntegral base (gradientSquared (fun x => u (x, t)))
    let D := Real.sqrt (34 * G)
    let V := A / Real.sqrt scale
    have hG : 0 ≤ G := integral_nonneg (gradientSquared_nonneg _)
    have hD : D ^ 2 = 34 * G := Real.sq_sqrt (by positivity)
    have hgrad := hu.mixedConvectionSignals_shellGradient_bound ht' K S E hE₀ a ha ha₁ haK base second
    have hVsq (j : Fin 3) : ‖v t j‖ ^ 2 ≤ V ^ 2 := by
      have hcapped : (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2 / scale :=
        (le_div_iff₀ hscale).mpr (by simpa only [mul_comm] using hcap t ht)
      have hsum := (sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic E hE₀ a ha ha₁ ha₀ (c t)).trans hcapped
      have hVeq : V ^ 2 = A ^ 2 / scale := by dsimp only [V]; rw [div_pow, Real.sq_sqrt hscale.le]
      rw [hVeq]
      exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖v t k‖) (Finset.mem_univ j)).trans hsum
    have hout (j : Fin 3) (k : ℕ) (_ : k ∈ S) :
        ‖periodicDyadicUnmaskedShellCoefficients k (periodicMixedConvectionSignals (f t) (v t) second 2 j)‖ ≤ V := by
      have hslot : periodicMixedConvectionSignals (f t) (v t) second 2 = v t := by cases second <;> rfl
      rw [hslot]
      have hshell : ‖periodicDyadicUnmaskedShellCoefficients k (v t j)‖ ^ 2 ≤ ‖v t j‖ ^ 2 := by
        simpa only [Finset.sum_singleton] using sum_unmaskedShell_norm_sq_le {k} (v t j)
      exact le_of_sq_le_sq (hshell.trans (hVsq j)) (by dsimp only [V]; positivity)
    have hhigh : ‖R t‖ ≤ C₀ * (((2 : ℝ) ^ root) ^ 2 * Real.sqrt ((2 : ℝ) ^ root)) *
        ((2 : ℝ) ^ cut)⁻¹ ^ 2 * D * D * V :=
      hnorm S hroot _ w hW (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by dsimp only [V]; positivity)
        (fun j => (hgrad 0 j).trans_eq hD.symm) (fun j => (hgrad 1 j).trans_eq hD.symm) hout
    rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht']
    calc
      _ ≤ scale * ‖R t‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hscale.le
      _ ≤ scale * (C₀ * (8 * (scale ^ 2 * Real.sqrt scale)) * ((2 : ℝ) ^ cut)⁻¹ ^ 2 * D * D * V) := by
        refine mul_le_mul_of_nonneg_left (hhigh.trans ?_) hscale.le
        gcongr
      _ = (272 * C₀) * A * G * (scale ^ 3 * ((2 : ℝ) ^ cut)⁻¹ ^ 2) := by
        rw [show C₀ * (8 * (scale ^ 2 * Real.sqrt scale)) * ((2 : ℝ) ^ cut)⁻¹ ^ 2 * D * D * V =
          C₀ * (8 * (scale ^ 2 * Real.sqrt scale)) * ((2 : ℝ) ^ cut)⁻¹ ^ 2 * D ^ 2 * V by ring, hD]
        dsimp only [V]
        field_simp [(Real.sqrt_pos.mpr hscale).ne']
        ring
      _ ≤ (272 * C₀) * A * G := mul_le_of_le_one_right (by positivity) hρ
      _ ≤ C * A * G := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ hA.le) hG
        exact le_add_of_nonneg_right zero_le_one
      _ = _ := by change C * A * G = C * A / ν * (ν * G); field_simp [hν.ne']
  have hdiss := (intervalIntegrable_iff_integrableOn_Ioc_of_le hrq).mpr
    ((dissipationDensity_integrableOn (ν := ν) hu.velocitySmooth hq base).mono_set
      (show Ioc r q ⊆ Icc 0 q from fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩))
  have hwork : scale * |∫ t in r..q, (R t).re| ≤ (C * A / ν) * (dissipationMeasure T ν base u (Ioc r q)).toReal := by
    have hreal := Complex.continuous_re.comp_continuousOn hR
    calc
      _ ≤ scale * ∫ t in r..q, |(R t).re| := mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm (f := fun t => (R t).re) hrq)) hscale.le
      _ = ∫ t in r..q, scale * |(R t).re| := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ t in r..q, (C * A / ν) * dissipationDensity T ν base u t := intervalIntegral.integral_mono_on hrq
        ((hreal.abs.const_mul scale).intervalIntegrable_of_Icc hrq) (hdiss.const_mul _) hpoint
      _ = _ := by rw [intervalIntegral.integral_const_mul, dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrq hq]
  have h := mul_le_mul_of_nonneg_left (hcharge.trans hwork) hν.le
  apply (div_le_iff₀ (mul_pos hC hA)).mpr
  convert h using 1
  field_simp [hν.ne']

/-- Apply the high input estimate to one cell of the signed registry. -/
theorem SolvesOn.exists_highInputTransitionCell_payment {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {r q scale B A d : ℝ}, 0 ≤ r → r ≤ q → q < T → 0 < scale → 0 < B → 0 < A →
      ∀ (K : Finset ℤ) (S O : Finset ℕ) (cut : ℕ), O ⊆ S → scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut →
      (∀ c ∈ O, c ≤ cut ∧ (2 : ℝ) ^ c ≤ B * scale) →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (L : ℝ) (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior)
        (i : CellLabel) (base : Space),
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      (∀ t ∈ Icc r q, scale * (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2) →
      d ≤ scale * |periodicHighInputTransitionCellRun r L S O cut f v core exterior hcore hexterior i q| →
      ν * d / (C * (B ^ 2 * Real.sqrt B) * A) ≤ (dissipationMeasure T ν base u (Ioc r q)).toReal := by
  obtain ⟨C, hC, hpay⟩ := hu.exists_highInputConvection_payment hν
  refine ⟨C, hC, ?_⟩
  intro r q scale B A d hr hrq hq hscale hB hA K S O cut hOS hcut hO E hE₀ a ha ha₁ ha₀ haK L core exterior
    hcore hexterior i base c f v Q hcap hcharge
  let w (j k l : ℕ) := (periodicTransitionCell L core exterior hcore hexterior i j k l).indicator (fun _ => (1 : ℂ))
  have hw (j k l : ℕ) : Measurable (w j k l) := measurable_const.indicator
    (measurableSet_periodicTransitionCell L core exterior hcore hexterior i j k l)
  have hw₁ (j k l : ℕ) (z : PacketTriple) : ‖w j k l z‖ ≤ 1 := by
    classical
    dsimp only [w]
    rw [Set.indicator_apply]
    split <;> simp
  exact hpay hr hrq hq hscale hB hA K S O cut hOS hcut hO E hE₀ a ha ha₁ ha₀ haK i.1 base w hw hw₁ hcap hcharge

/-- The high input integral and the retained low input integral add to the
    original signed work on the given output shells. -/
theorem periodicTransitionCell_outputWork_eq_high_add_low {r q L : ℝ} (hrq : r ≤ q)
    (S O : Finset ℕ) (hOS : O ⊆ S) (cut : ℕ) (f v : ℝ → Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ j, ContinuousOn (fun t => f t j) (Icc r q)) (hv : ∀ j, ContinuousOn (fun t => v t j) (Icc r q))
    (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior) (i : CellLabel) :
    let g (t : ℝ) := periodicMixedConvectionSignals (f t) (v t) i.1
    let w (a b c : ℕ) := (periodicTransitionCell L core exterior hcore hexterior i a b c).indicator (fun _ => (1 : ℂ))
    (∫ t in r..q, (periodicDyadicConvectionAnalysisBox S S O (g t) w).re) =
      periodicHighInputTransitionCellRun r L S O cut f v core exterior hcore hexterior i q +
        (∫ t in r..q, (periodicDyadicConvectionAnalysisBox S S O (g t)
          (fun a b c z => if max a b ≤ cut + 2 then w a b c z else 0)).re) := by
  intro g w
  have hg := continuousOn_periodicMixedConvectionSignals f v hf hv i.1
  have hw (a b c : ℕ) : Measurable (w a b c) := measurable_const.indicator
    (measurableSet_periodicTransitionCell L core exterior hcore hexterior i a b c)
  have hw₁ (a b c : ℕ) (z : PacketTriple) : ‖w a b c z‖ ≤ 1 := by
    classical
    dsimp only [w]
    rw [Set.indicator_apply]
    split <;> simp
  have hIntegrable (w₀ : ℕ → ℕ → ℕ → PacketTriple → ℂ)
      (hm : ∀ a b c, Measurable (w₀ a b c)) (hn : ∀ a b c z, ‖w₀ a b c z‖ ≤ 1) :
      IntervalIntegrable (fun t => (periodicDyadicConvectionAnalysisBox S S O (g t) w₀).re) volume r q := by
    have hpad (t : ℝ) : periodicDyadicConvectionAnalysisBox S S O (g t) w₀ =
        periodicDyadicConvectionAnalysisSum S (g t) (fun a b c z => if c ∈ O then w₀ a b c z else 0) := by
      unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_subset hOS]
      · exact Finset.sum_congr rfl fun c hc => by simp only [if_pos hc]
      · intro c _ hc
        simp [periodicDyadicSelectedConvectionForm, hc]
    simp_rw [hpad]
    apply ContinuousOn.intervalIntegrable_of_Icc hrq
    apply Complex.continuous_re.comp_continuousOn
    apply continuousOn_periodicDyadicConvectionAnalysisSum S g hg
    · intro a b c
      split_ifs
      · exact hm a b c
      · exact measurable_const
    · intro a b c z
      split_ifs
      · exact hn a b c z
      · simp
  have hHi : IntervalIntegrable (fun t => (periodicHighInputAnalysisBox S O cut (g t) w).re) volume r q := by
    unfold periodicHighInputAnalysisBox
    apply hIntegrable
    · intro a b c
      split_ifs
      · exact hw a b c
      · exact measurable_const
    · intro a b c z
      split_ifs
      · exact hw₁ a b c z
      · simp
  have hLo : IntervalIntegrable (fun t => (periodicDyadicConvectionAnalysisBox S S O (g t)
      (fun a b c z => if max a b ≤ cut + 2 then w a b c z else 0)).re) volume r q := by
    apply hIntegrable
    · intro a b c
      split_ifs
      · exact hw a b c
      · exact measurable_const
    · intro a b c z
      split_ifs
      · exact hw₁ a b c z
      · simp
  simp_rw [periodicDyadicConvectionAnalysisBox_eq_high_add_low S O cut (w := w), Complex.add_re]
  exact intervalIntegral.integral_add hHi hLo

/-- If the output-restricted cell has a signed charge of at least `d`,
    either its interval pays at the high input threshold, or the low input
    contribution retains at least half of `d` with the same sign. -/
theorem SolvesOn.exists_transitionCell_payment_or_signed_lowWork {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {r q scale B A d : ℝ}, 0 ≤ r → r ≤ q → q < T → 0 < scale → 0 < B → 0 < A →
      ∀ (K : Finset ℤ) (S O : Finset ℕ) (cut : ℕ), O ⊆ S → scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut →
      (∀ c ∈ O, c ≤ cut ∧ (2 : ℝ) ^ c ≤ B * scale) →
      ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ z, 0 ≤ a z) → (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (L : ℝ) (core exterior : Set Phase) (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior)
        (i : CellLabel) (base : Space),
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let g (t : ℝ) := periodicMixedConvectionSignals (f t) (v t) i.1
      let w (j k l : ℕ) := (periodicTransitionCell L core exterior hcore hexterior i j k l).indicator (fun _ => (1 : ℂ))
      let full := ∫ t in r..q, (periodicDyadicConvectionAnalysisBox S S O (g t) w).re
      let low := ∫ t in r..q, (periodicDyadicConvectionAnalysisBox S S O (g t)
        (fun j k l z => if max j k ≤ cut + 2 then w j k l z else 0)).re
      (∀ t ∈ Icc r q, scale * (∑ j : Fin 3, (⟪Q (f t j), (f t j : PeriodicSignalL2)⟫_ℂ).re) ≤ A ^ 2) →
      ∀ η : ℝ, |η| ≤ 1 → d ≤ scale * (η * full) →
        ν * (d / 2) / (C * (B ^ 2 * Real.sqrt B) * A) ≤ (dissipationMeasure T ν base u (Ioc r q)).toReal ∨
        d / 2 ≤ scale * (η * low) := by
  obtain ⟨C, hC, hpay⟩ := hu.exists_highInputTransitionCell_payment hν
  refine ⟨C, hC, ?_⟩
  intro r q scale B A d hr hrq hq hscale hB hA K S O cut hOS hcut hO E hE₀ a ha ha₁ ha₀ haK L core exterior
    hcore hexterior i base c f v Q g w full low hcap η hη hd
  let high := periodicHighInputTransitionCellRun r L S O cut f v core exterior hcore hexterior i q
  by_cases hhigh : d / 2 ≤ scale * |high|
  · exact Or.inl (hpay hr hrq hq hscale hB hA K S O cut hOS hcut hO E hE₀ a ha ha₁ ha₀ haK L core exterior
      hcore hexterior i base hcap hhigh)
  · have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r q) :=
      (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
    have hf := continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc
    have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc
    have hsplit : full = high + low :=
      periodicTransitionCell_outputWork_eq_high_add_low hrq S O hOS cut f v hf hv core exterior hcore hexterior i
    have hsigned : η * high ≤ |high| := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hη)
    have hsmall := (mul_le_mul_of_nonneg_left hsigned hscale.le).trans_lt (lt_of_not_ge hhigh)
    rw [hsplit, mul_add, mul_add] at hd
    exact Or.inr (by linarith only [hsmall, hd])

/-- Choose the input cutoff before the mask and its shell lists. -/
theorem exists_transitionInputCutoff_uniform {scale B : ℝ} (hscale : 1 ≤ scale) :
    ∃ cut : ℕ, scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut ∧
      (2 : ℝ) ^ cut ≤ 2 * (max 1 B * (scale * Real.sqrt scale)) ∧
      ∀ c : ℕ, (2 : ℝ) ^ c ≤ B * scale → c ≤ cut := by
  classical
  let P := max 1 B * (scale * Real.sqrt scale)
  have hsqrt : 1 ≤ Real.sqrt scale := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hscale
  have hscaleP : scale * Real.sqrt scale ≤ P := by
    dsimp only [P]
    exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have hBP : B * scale ≤ P := by
    dsimp only [P]
    calc
      _ ≤ max 1 B * scale := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hsqrt)
        ((zero_le_one (α := ℝ)).trans (le_max_left _ _))
  have hP : 1 ≤ P := hscale.trans ((le_mul_of_one_le_right (by linarith) hsqrt).trans hscaleP)
  have hExists : ∃ k : ℕ, P ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt P (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  let cut := Nat.find hExists
  have hcut : P ≤ (2 : ℝ) ^ cut := Nat.find_spec hExists
  have hupper : (2 : ℝ) ^ cut ≤ 2 * P := by
    cases h : cut with
    | zero => rw [pow_zero]; linarith
    | succ k =>
        have hk : ¬ P ≤ (2 : ℝ) ^ k := Nat.find_min hExists (show k < cut by omega)
        rw [pow_succ]
        linarith only [lt_of_not_ge hk]
  refine ⟨cut, hscaleP.trans hcut, hupper, fun c hc => le_of_not_gt fun h => ?_⟩
  exact (not_lt_of_ge (hc.trans (hBP.trans hcut))) (pow_lt_pow_right₀ (by norm_num) h)

/-- Choose the root and base cutoff before the output shell list is known. -/
theorem exists_periodicInputCutoffAtOutput {scale : ℝ} (hscale : 1 ≤ scale) :
    ∃ root cut : ℕ, root ≤ cut ∧ scale ≤ (2 : ℝ) ^ root ∧ (2 : ℝ) ^ root ≤ 2 * scale ∧
      scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut ∧ (2 : ℝ) ^ cut ≤ 2 * (scale * Real.sqrt scale) := by
  classical
  have hexists : ∃ k : ℕ, scale ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt scale (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  let root := Nat.find hexists
  have hfrequency : (2 : ℝ) ^ root ≤ 2 * scale := by
    cases h : root with
    | zero => rw [pow_zero]; linarith only [hscale]
    | succ k =>
        have hk : ¬ scale ≤ (2 : ℝ) ^ k := Nat.find_min hexists (show k < root by omega)
        rw [pow_succ]
        linarith only [lt_of_not_ge hk]
  obtain ⟨base, hbase, hbaseUpper, _⟩ := exists_transitionInputCutoff_uniform (B := 1) hscale
  let cut := max root base
  refine ⟨root, cut, le_max_left _ _, Nat.find_spec hexists, hfrequency, ?_, ?_⟩
  · exact hbase.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  · have hsqrt : 1 ≤ Real.sqrt scale := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hscale
    have hroot := hfrequency.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (zero_le_one.trans hscale) hsqrt) (by norm_num : (0 : ℝ) ≤ 2))
    rcases le_total root base with h | h
    · simpa only [cut, max_eq_right h, max_self, one_mul] using hbaseUpper
    · simpa only [cut, max_eq_left h] using hroot

/-- All retained input modes lie below a fixed multiple of
    `scale * sqrt scale`. -/
theorem exists_transitionInputCutoff {scale B : ℝ} (hscale : 1 ≤ scale) (O : Finset ℕ)
    (hO : ∀ c ∈ O, (2 : ℝ) ^ c ≤ B * scale) :
    ∃ cut : ℕ, scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut ∧
      (∀ c ∈ O, c ≤ cut ∧ (2 : ℝ) ^ c ≤ B * scale) ∧
      ∀ k ≤ cut + 2, ∀ n ∈ periodicDyadicBandModes (k : ℤ),
        frequencyMagnitude n < 32 * max 1 B * (scale * Real.sqrt scale) := by
  obtain ⟨cut, hcut, hupper, houtput⟩ := exists_transitionInputCutoff_uniform (B := B) hscale
  refine ⟨cut, hcut, fun c hc => ⟨houtput c (hO c hc), hO c hc⟩, ?_⟩
  intro k hk n hn
  have hfreq := (mem_periodicDyadicBandModes.mp hn).2
  rw [periodicDyadicScale, zpow_natCast] at hfreq
  calc
    _ < 4 * (2 : ℝ) ^ k := hfreq
    _ ≤ 4 * (2 : ℝ) ^ (cut + 2) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by norm_num)
    _ = 16 * (2 : ℝ) ^ cut := by rw [pow_add]; ring
    _ ≤ 16 * (2 * (max 1 B * (scale * Real.sqrt scale))) := mul_le_mul_of_nonneg_left hupper (by norm_num)
    _ = _ := by ring

end NavierStokes
