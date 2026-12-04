import AnnularRecurrentCore
import PeriodicMixedSourceTransposition

/-!
# Finite packet interactions at a recurrent first crossing

The physical input cutoff keeps the active annular mask unchanged. Its
convection work therefore has a finite-section mixed-form representation.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "PacketTriple" => (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector)
local notation "ModulationTriple" => WaveVector × WaveVector × WaveVector

/-- Nonzero Fourier modes at or below the physical input cutoff. -/
noncomputable def annularCutoffModes (cutoff : ℝ) : Finset WaveVector :=
  (waveBox ⌈cutoff⌉₊).filter fun n => n ≠ 0 ∧ frequencyMagnitude n ≤ cutoff

theorem mem_annularCutoffModes {cutoff : ℝ} {n : WaveVector} :
    n ∈ annularCutoffModes cutoff ↔ n ≠ 0 ∧ frequencyMagnitude n ≤ cutoff := by
  rw [annularCutoffModes, Finset.mem_filter]
  refine ⟨And.right, fun hn => ⟨mem_waveBox.mpr ?_, hn⟩⟩
  intro i
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hnorm : Real.sqrt (waveLengthSq n) ≤ frequencyMagnitude n :=
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) hπ).trans_eq (by rw [frequencyMagnitude, mul_comm])
  exact (wave_coordinate_le n i).trans (hnorm.trans (hn.2.trans (Nat.le_ceil _)))

theorem zero_notMem_annularCutoffModes (cutoff : ℝ) : 0 ∉ annularCutoffModes cutoff :=
  fun h => (mem_annularCutoffModes.mp h).1 rfl

noncomputable def annularCutoffVelocityModes (cutoff : ℝ) (u : Velocity) (t : ℝ)
    (n : WaveVector) : ComplexVelocity :=
  if n ∈ annularCutoffModes cutoff then velocityFourierCoeff (fun x => u (x, t)) n else 0

theorem SolvesOn.lowInputModes_eq_annularCutoffVelocityModes {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (ht : t ∈ Ico 0 T) (cutoff : ℝ) :
    lowInputModes cutoff (velocityFourierCoeff (fun x => u (x, t))) = annularCutoffVelocityModes cutoff u t := by
  let c := velocityFourierCoeff (fun x => u (x, t))
  have hzero : c 0 = 0 := (hu.velocityFourierCoeff_zero_eq_initial hν ht).trans hmean
  funext n
  by_cases hn : n = 0
  · subst n
    change lowInputModes cutoff c 0 = _
    simp [lowInputModes, annularCutoffVelocityModes, hzero, zero_notMem_annularCutoffModes]
  · change (if frequencyMagnitude n ≤ cutoff then c n else 0) =
      if n ∈ annularCutoffModes cutoff then c n else 0
    have heq : n ∈ annularCutoffModes cutoff ↔ frequencyMagnitude n ≤ cutoff :=
      mem_annularCutoffModes.trans (and_iff_right hn)
    by_cases h : frequencyMagnitude n ≤ cutoff
    · rw [if_pos h, if_pos (heq.mpr h)]
    · rw [if_neg h, if_neg (fun hm => h (heq.mp hm))]

noncomputable def annularMixedCutoffSignals (K : Finset ℤ) (cutoff : ℝ) (u : Velocity)
    (t : ℝ) (second : Bool) : Fin 3 → Fin 3 → PeriodicMeanZeroL2 :=
  let D := annularCutoffModes cutoff
  let hD₀ := zero_notMem_annularCutoffModes cutoff
  let c := annularCutoffVelocityModes cutoff u t
  let f := periodicSolenoidalSectionSignal D hD₀ c
  let v := periodicLerayLocalizedSectionSignal D hD₀ (annularVisitSoftUnionMask K)
    (annularVisitSoftUnionMask_measurable K) (annularVisitSoftUnionMask_abs_le_one K) c
  periodicMixedConvectionSignals f v second

private theorem SolvesOn.continuousOn_annularMixedCutoffSignals {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hs : s < T) (K : Finset ℤ) (cutoff : ℝ)
    (b : Bool) (i j : Fin 3) : ContinuousOn (fun t => annularMixedCutoffSignals K cutoff u t b i j) (Icc r s) := by
  let D := annularCutoffModes cutoff
  let hD₀ := zero_notMem_annularCutoffModes cutoff
  let a := annularVisitSoftUnionMask K
  let ha := annularVisitSoftUnionMask_measurable K
  let ha₁ := annularVisitSoftUnionMask_abs_le_one K
  let c := annularCutoffVelocityModes cutoff u
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r s) := by
    by_cases hn : n ∈ D
    · have heq (t : ℝ) : c t n = velocityFourierCoeff (fun x => u (x, t)) n := if_pos hn
      simp_rw [heq]
      exact (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
    · have heq (t : ℝ) : c t n = 0 := if_neg hn
      simp_rw [heq]
      exact continuousOn_const
  have hf := continuousOn_periodicSolenoidalSectionSignal D hD₀ c hc j
  have hv := continuousOn_periodicLerayLocalizedSectionSignal D hD₀ a ha ha₁ c hc j
  cases b
  · fin_cases i
    · exact hf.sub hv
    · exact hf
    · exact hv
  · fin_cases i
    · exact hv
    · exact hf.sub hv
    · exact hv

theorem fourierOutputPairing_scaled_periodicConvectionWork (E : Finset WaveVector)
    (c v : WaveVector → ComplexVelocity) (scale : ℝ) :
    fourierOutputPairing E (fullProjectedConvection c c) (fun n => ((scale : ℂ)⁻¹) • v n) =
      ((scale : ℂ)⁻¹) * periodicConvectionWork E c c v := by
  rw [periodicConvectionWork, ← periodicBandPairing_eq_inner]
  unfold fourierOutputPairing periodicBandPairing
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, Complex.conj_ofReal]
  ring

/-- In the padded Fourier section, the two mixed packet forms give exactly
    the cutoff work tested against the original annular mask. -/
theorem SolvesOn.annularVisit_lowInput_eq_mixedCutoff {T ν scale origin ratio : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : 0 ∉ E)
    (hK : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (hED : E ⊆ annularCutoffModes (ratio * scale)) :
    ∃ S : Finset ℕ, ∀ τ, physicalTime scale origin τ ∈ Ico 0 T →
      let t := physicalTime scale origin τ
      let A (second : Bool) := periodicDyadicConvectionAnalysisSum S
        (annularMixedCutoffSignals K (ratio * scale) u t second) (fun _ _ _ _ => 1)
      (normalizedLowInputPairing E scale origin ratio u
        (annularVisitNormalizedTest K E scale origin u) τ).re = scale⁻¹ * (A false + A true).re := by
  let cutoff := ratio * scale
  let D := annularCutoffModes cutoff
  let hD₀ := zero_notMem_annularCutoffModes cutoff
  have hDR (n : WaveVector) : -n ∈ D ↔ n ∈ D := by
    simp only [D, mem_annularCutoffModes, neg_ne_zero, frequencyMagnitude_neg]
  obtain ⟨S, hS⟩ := exists_re_periodicConvectionWork_localized_eq_mixed_analysisSums D hD₀ hDR
  refine ⟨S, fun τ ht => ?_⟩
  let t := physicalTime scale origin τ
  let w (x : Space) := u (x, t)
  let c := velocityFourierCoeff w
  let cut := annularCutoffVelocityModes cutoff u t
  let v := annularVisitTestModes K E c
  let a := annularVisitSoftUnionMask K
  let ha := annularVisitSoftUnionMask_measurable K
  let ha₁ := annularVisitSoftUnionMask_abs_le_one K
  let vD := periodicDyadicLerayLocalizedModes D a ha ha₁ cut
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hmean₀ : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
  have hcut : lowInputModes cutoff c = cut :=
    hu.lowInputModes_eq_annularCutoffVelocityModes hν hmean₀ ht cutoff
  have hcut₀ (n : WaveVector) (hn : n ∉ D) : cut n = 0 := if_neg hn
  have hcutR (n : WaveVector) : cut (-n) = conjugateVelocity (cut n) := by
    by_cases hn : n ∈ D
    · rw [show cut (-n) = c (-n) from if_pos ((hDR n).mpr hn), show cut n = c n from if_pos hn]
      exact velocityFourierCoeff_hermitian hw n
    · rw [hcut₀ _ (fun h => hn ((hDR n).mp h)), hcut₀ _ hn]
      simp
  have hsol (n : WaveVector) : waveDot n (cut n) = 0 := by
    by_cases hn : n ∈ D
    · rw [show cut n = c n from if_pos hn]
      exact velocityFourierCoeff_solenoidal hw n
    · rw [hcut₀ n hn, waveDot_zero_value]
  have hmask (k : ℤ) (hk : k ∉ K) (z : PacketTorus × WaveVector) : a (k, z) = 0 := by
    rw [show a (k, z) = annularVisitSoftUnionMask K (k, z) from rfl, annularVisitSoftUnionMask_apply, if_neg hk]
  have hv : v = vD := periodicDyadicLerayLocalizedModes_eq_of_active_agreement K E D
    hK (fun k hk => (hK k hk).trans hED) hE₀ hD₀ a ha ha₁ hmask c cut
    (fun k hk n hn => (if_pos (hED (hK k hk hn))).symm)
  have hv₀ (n : WaveVector) (hn : n ∉ E) : v n = 0 := if_neg hn
  have hmix := hS a ha ha₁
    (fun k x n => by simp only [a, annularVisitSoftUnionMask_apply]) cut hcut₀ hcutR hsol
  change (fourierOutputPairing E (fullProjectedConvection (lowInputModes cutoff c) (lowInputModes cutoff c))
    (fun n => ((scale : ℂ)⁻¹) • v n)).re = _
  rw [hcut, fourierOutputPairing_scaled_periodicConvectionWork,
    ← periodicConvectionWork_eq_on_test_support hED cut cut v hv₀, hv,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, hmix]
  rfl

/-- Integrating the cutoff identity in physical time keeps its sign and
    gives precisely the root-scale multiplier in the energy balance. -/
theorem SolvesOn.integral_annularVisit_lowInput_eq_mixedCutoff {T ν scale origin ratio r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T)
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : 0 ∉ E)
    (hK : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (hED : E ⊆ annularCutoffModes (ratio * scale)) :
    ∃ S : Finset ℕ, ∀ q ∈ Icc r s,
      let W (b : Bool) (t : ℝ) := (periodicDyadicConvectionAnalysisSum S
        (annularMixedCutoffSignals K (ratio * scale) u t b) (fun _ _ _ _ => 1)).re
      (∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin q),
        normalizedLowInputPairing E scale origin ratio u (annularVisitNormalizedTest K E scale origin u) τ).re =
          scale * ((∫ t in r..q, W false t) + (∫ t in r..q, W true t)) := by
  obtain ⟨S, hS⟩ := hu.annularVisit_lowInput_eq_mixedCutoff (scale := scale) (origin := origin)
    hν hu₀ hmean K E hE₀ hK hED
  refine ⟨S, ?_⟩
  intro q hq W
  let a := normalizedTime scale origin r
  let b := normalizedTime scale origin q
  let I := Ioc a b
  let G := annularVisitNormalizedTest K E scale origin u
  let F := normalizedConvectionPairing E scale origin u G
  let H := normalizedHighInputPairing E scale origin ratio u G
  let L := normalizedLowInputPairing E scale origin ratio u G
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hqT := hq.2.trans_lt hs
  have ha : physicalTime scale origin a = r := physicalTime_normalizedTime hscale.ne' _ _
  have hb : physicalTime scale origin b = q := physicalTime_normalizedTime hscale.ne' _ _
  have hmap : MapsTo (physicalTime scale origin) (Icc a b) (Icc r q) := fun τ ht =>
    ⟨ha.symm.trans_le (physicalTime_monotone scale origin ht.1),
      (physicalTime_monotone scale origin ht.2).trans_eq hb⟩
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r q) :=
    (hu.continuousOn_velocityFourierCoeff hqT n).mono (Icc_subset_Icc_left hr)
  have htime : Continuous (physicalTime scale origin) := by unfold physicalTime; fun_prop
  have hG (n : WaveVector) : ContinuousOn (fun τ => G τ n) (Icc a b) :=
    ((continuousOn_periodicLerayLocalizedModes E (annularVisitSoftUnionMask K)
      (annularVisitSoftUnionMask_measurable K) (annularVisitSoftUnionMask_abs_le_one K) c hc n).comp
        htime.continuousOn hmap).const_smul _
  obtain ⟨hF, hH⟩ := hu.integrableOn_normalizedConvectionPairings (ratio := ratio)
    hscale.ne' hr hqT E G (fun n _ => hG n)
  have hL : IntegrableOn L I := (hF.sub hH).congr (by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    have heq := normalizedConvectionPairing_eq_low_add_high (ratio := ratio) hu
      (physicalTime_mem_Ico hscale.ne' hr hqT (Ioc_subset_Icc_self hτ)) E G
    change F τ - H τ = L τ
    change F τ = L τ + H τ at heq
    rw [heq, add_sub_cancel_right])
  let X (t : ℝ) := W false t + W true t
  have hpoint : ∀ᵐ τ ∂volume.restrict I, (L τ).re = scale⁻¹ * X (physicalTime scale origin τ) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact hS τ (physicalTime_mem_Ico hscale.ne' hr hqT (Ioc_subset_Icc_self hτ))
  have hchange := intervalIntegral.integral_comp_mul_add
    (a := a) (b := b) (c := scale⁻¹ ^ 2) X (pow_ne_zero _ (inv_ne_zero hscale.ne')) origin
  change (∫ τ in a..b, X (physicalTime scale origin τ)) =
    (scale⁻¹ ^ 2)⁻¹ • (∫ t in physicalTime scale origin a..physicalTime scale origin b, X t) at hchange
  rw [ha, hb, inv_pow, inv_inv, smul_eq_mul] at hchange
  have hW (b : Bool) : IntervalIntegrable (W b) volume r q := by
    apply (Complex.continuous_re.comp_continuousOn ?_).intervalIntegrable_of_Icc hq.1
    exact continuousOn_periodicDyadicConvectionAnalysisSum S _ (fun i j =>
      hu.continuousOn_annularMixedCutoffSignals hr hqT K (ratio * scale) b i j) _
      (fun _ _ _ => measurable_const) (fun _ _ _ _ => norm_one.le)
  calc
    _ = ∫ τ in I, (L τ).re := (Complex.reCLM.integral_comp_comm hL).symm
    _ = scale⁻¹ * (∫ τ in a..b, X (physicalTime scale origin τ)) := by
      rw [integral_congr_ae hpoint, integral_const_mul,
        ← intervalIntegral.integral_of_le (normalizedTime_monotone scale origin hq.1)]
    _ = _ := by
      rw [hchange, ← mul_assoc, show scale⁻¹ * scale ^ 2 = scale by field_simp [hscale.ne']]
      exact congrArg (fun z => scale * z) (intervalIntegral.integral_add (hW false) (hW true))

private theorem annularMixedCutoffSignals_coeff_eq_zero (K : Finset ℤ) (cutoff : ℝ)
    (u : Velocity) (t : ℝ) (b : Bool) (i j : Fin 3) {n : WaveVector} (hn : n ∉ annularCutoffModes cutoff) :
    periodicModeFunctional n (annularMixedCutoffSignals K cutoff u t b i j) = 0 := by
  let D := annularCutoffModes cutoff
  let hD₀ := zero_notMem_annularCutoffModes cutoff
  let c := annularCutoffVelocityModes cutoff u t
  let f := periodicSolenoidalSectionSignal D hD₀ c
  let v := periodicLerayLocalizedSectionSignal D hD₀ (annularVisitSoftUnionMask K)
    (annularVisitSoftUnionMask_measurable K) (annularVisitSoftUnionMask_abs_le_one K) c
  have hf : periodicModeFunctional n (f j) = 0 :=
    (mFourierCoeff_periodicModeSynthesis D _ n).trans (if_neg hn)
  have hv : periodicModeFunctional n (v j) = 0 :=
    (mFourierCoeff_periodicModeSynthesis D _ n).trans (if_neg hn)
  have hd : periodicModeFunctional n ((f j - v j : PeriodicMeanZeroL2) : PeriodicSignalL2) = 0 := by
    rw [Submodule.coe_sub, map_sub, hf, hv, sub_self]
  change periodicModeFunctional n (periodicMixedConvectionSignals f v b i j) = 0
  cases b
  · fin_cases i
    · exact hd
    · exact hf
    · exact hv
  · fin_cases i
    · exact hv
    · exact hd
    · exact hv

private theorem exists_uniform_coefficientPower_of_finite_modes {r s : ℝ} (f : ℝ → PeriodicMeanZeroL2)
    (hf : ContinuousOn f (Icc r s)) (D : Finset WaveVector)
    (hD : ∀ t ∈ Icc r s, ∀ n ∉ D, periodicModeFunctional n (f t) = 0) (p : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc r s,
      periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (f t)) ≤ ENNReal.ofReal (B ^ 2) := by
  have hcoeff (n : WaveVector) :
      ∃ B : ℝ, ∀ t ∈ Icc r s, ‖periodicModeFunctional n (f t)‖ ≤ B := by
    exact isCompact_Icc.exists_bound_of_continuousOn
      (((periodicModeFunctional n).continuous.comp periodicMeanZero.subtypeL.continuous).comp_continuousOn hf)
  choose B hB using hcoeff
  let P := ∑ n ∈ D, (frequencyMagnitude n ^ p * max 0 (B n)) ^ 2
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt P, Real.sqrt_nonneg _, fun t ht => ?_⟩
  rw [Real.sq_sqrt hP]
  refine (periodicDyadicCoefficientPower_univ_analysis_le_modes p (f t)).trans ?_
  rw [tsum_eq_sum (s := D) (fun n hn => by
    simp [periodicModePower, ← periodicModeFunctional_apply, hD t ht n hn])]
  rw [show P = ∑ n ∈ D, (frequencyMagnitude n ^ p * max 0 (B n)) ^ 2 from rfl,
    ENNReal.ofReal_sum_of_nonneg (fun n _ => sq_nonneg _)]
  apply Finset.sum_le_sum
  intro n _
  have hn : 0 ≤ frequencyMagnitude n ^ p := pow_nonneg (frequencyMagnitude_nonneg n) p
  rw [periodicModePower, ← periodicModeFunctional_apply, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow hn,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (mul_nonneg hn (norm_nonneg _))
      (mul_le_mul_of_nonneg_left ((hB n t ht).trans (le_max_right _ _)) hn) _)

private theorem SolvesOn.uniform_annularMixedCutoff_power {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hs : s < T) (K : Finset ℤ) (cutoff : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc r s, ∀ b i j,
      periodicDyadicCoefficientPower (periodicConvectionAnalysisWeight i) univ
        (periodicDyadicGaussianIsometry (annularMixedCutoffSignals K cutoff u t b i j)) ≤ ENNReal.ofReal (B ^ 2) := by
  have hb (b : Bool) (i j : Fin 3) := exists_uniform_coefficientPower_of_finite_modes
    (fun t => annularMixedCutoffSignals K cutoff u t b i j)
    (hu.continuousOn_annularMixedCutoffSignals hr hs K cutoff b i j) (annularCutoffModes cutoff)
    (fun t _ n hn => annularMixedCutoffSignals_coeff_eq_zero K cutoff u t b i j hn)
    (periodicConvectionAnalysisWeight i)
  choose B hB hb using hb
  let M := ∑ b : Bool, ∑ i : Fin 3, ∑ j : Fin 3, B b i j
  refine ⟨M, Finset.sum_nonneg (fun b _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hB b i j), fun t ht b i j => (hb b i j t ht).trans ?_⟩
  have hle : B b i j ≤ M := calc
    _ ≤ ∑ l : Fin 3, B b i l := Finset.single_le_sum (fun l _ => hB b i l) (Finset.mem_univ j)
    _ ≤ ∑ k : Fin 3, ∑ l : Fin 3, B b k l :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hB b k l) (Finset.mem_univ i)
    _ ≤ _ := Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ =>
      Finset.sum_nonneg fun m _ => hB k l m) (Finset.mem_univ b)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hB b i j) hle _)

private theorem SolvesOn.intervalIntegrable_annularMixedCutoff {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (K : Finset ℤ) (cutoff : ℝ) (S : Finset ℕ)
    (b : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ a b c, Measurable (w a b c)) (hw₁ : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    IntervalIntegrable (fun t => (periodicDyadicConvectionAnalysisSum S
      (annularMixedCutoffSignals K cutoff u t b) w).re) volume r s :=
  (Complex.continuous_re.comp_continuousOn (continuousOn_periodicDyadicConvectionAnalysisSum S _
    (fun i j => hu.continuousOn_annularMixedCutoffSignals hr hs K cutoff b i j) w hw hw₁)).intervalIntegrable_of_Icc hrs

private theorem norm_indicator_one_le (U : Set PacketTriple) (z : PacketTriple) :
    ‖U.indicator (fun _ => (1 : ℂ)) z‖ ≤ 1 := by
  classical
  rw [Set.indicator_apply]
  split <;> simp

/-- With a large enough phase-distance cutoff, discarding the off-relation
    triples from either mixed form costs arbitrarily little on every
    initial subinterval of the fixed regular block. -/
theorem SolvesOn.exists_annularMixedCutoff_near_error {T ν r s ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hε : 0 < ε)
    (K : Finset ℤ) (cutoff : ℝ) (S : Finset ℕ) :
    ∃ L > (0 : ℝ), ∀ b q, q ∈ Icc r s →
      let R := PeriodicConvectionCollarRegions.ofCoreExterior L b ∅ ∅ MeasurableSet.empty MeasurableSet.empty
      let f (t : ℝ) := annularMixedCutoffSignals K cutoff u t b
      |(∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (f t) (fun _ _ _ _ => 1)).re) -
        (∫ t in r..q, (R.transitionSum S (f t)).re)| < ε := by
  obtain ⟨B, hB, hpower⟩ := hu.uniform_annularMixedCutoff_power hr hs K cutoff
  obtain ⟨C₀, _, C, hC, hcollar⟩ := norm_sub_periodicDyadicConvectionAnalysisSum_transitionSum_le 1
  let Z := (s - r) * C * B ^ 3
  let L := Z / ε + 1
  have hZ : 0 ≤ Z := mul_nonneg (mul_nonneg (sub_nonneg.mpr hrs) hC) (pow_nonneg hB _)
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro b q hq R f
  let e := C / (1 + L) * B ^ 3
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hbound (t : ℝ) (ht : t ∈ Icc r s) :
      ‖periodicDyadicConvectionAnalysisSum S (f t) (fun _ _ _ _ => 1) - R.transitionSum S (f t)‖ ≤ e := by
    let near (c : Bool) (i : Fin 3) :=
      if i = (if c then (if b then 1 else 0) else 2) then (0 : ℝ) else B
    let budget : PeriodicConvectionCollarBudget R (f t) := {
      near := near
      full := fun _ => B
      near_nonneg := by intro c i; dsimp only [near]; split <;> positivity
      full_nonneg := fun _ => hB
      near_power := by
        intro c i j
        have hslot : R.slot c i = if i = (if c then (if b then 1 else 0) else 2) then ∅ else univ := by
          cases c <;> rfl
        rw [hslot]
        by_cases hi : i = (if c then (if b then 1 else 0) else 2)
        · simp only [near, if_pos hi]
          simp [periodicDyadicCoefficientPower]
        · simpa only [near, if_neg hi] using hpower t ht b i j
      full_power := hpower t ht b
    }
    refine (hcollar S hL.le R (f t) budget).trans_eq ?_
    cases b <;> norm_num [budget, near, PeriodicConvectionCollarBudget.error, e] <;> ring
  let F (t : ℝ) := (periodicDyadicConvectionAnalysisSum S (f t) (fun _ _ _ _ => 1)).re
  let G (t : ℝ) := (R.transitionSum S (f t)).re
  have hqT := hq.2.trans_lt hs
  have hF : IntervalIntegrable F volume r q :=
    hu.intervalIntegrable_annularMixedCutoff hr hq.1 hqT K cutoff S b _ (fun _ _ _ => measurable_const)
      (fun _ _ _ _ => norm_one.le)
  have hG : IntervalIntegrable G volume r q :=
    hu.intervalIntegrable_annularMixedCutoff hr hq.1 hqT K cutoff S b _
      (fun a b c => measurable_const.indicator (R.measurable_transition a b c))
      (fun a b c z => norm_indicator_one_le (R.transition a b c) z)
  change |(∫ t in r..q, F t) - (∫ t in r..q, G t)| < ε
  rw [← intervalIntegral.integral_sub hF hG]
  calc
    _ ≤ ∫ t in r..q, |F t - G t| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun t => F t - G t) (μ := volume) hq.1
    _ ≤ ∫ _ in r..q, e := by
      apply intervalIntegral.integral_mono_on hq.1 (hF.sub hG).abs intervalIntegrable_const
      intro t ht
      change |(periodicDyadicConvectionAnalysisSum S (f t) (fun _ _ _ _ => 1)).re -
        (R.transitionSum S (f t)).re| ≤ e
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hbound t ⟨ht.1, ht.2.trans hq.2⟩)
    _ = (q - r) * e := by rw [intervalIntegral.integral_const]; rfl
    _ ≤ (s - r) * e := mul_le_mul_of_nonneg_right (sub_le_sub_right hq.2 _) he
    _ < ε := by
      have hden : 0 < 1 + L := by positivity
      rw [show (s - r) * e = Z / (1 + L) by dsimp only [e, Z]; ring]
      apply (div_lt_iff₀ hden).mpr
      dsimp only [L]
      rw [show ε * (1 + (Z / ε + 1)) = Z + 2 * ε by field_simp [hε.ne']; ring]
      linarith only [hε]

/-- Each label specifies the mixed term and the three lattice modulations
    of a near-relation cell. -/
noncomputable def annularTransitionLabels (L : ℝ) (N : ℕ) : Finset (Bool × ModulationTriple) :=
  periodicTransitionLabels L N

noncomputable def annularTransitionCell (L : ℝ) (j : Bool × ModulationTriple)
    (a b c : ℕ) : Set PacketTriple :=
  periodicTransitionCell L ∅ ∅ MeasurableSet.empty MeasurableSet.empty j a b c

theorem measurableSet_annularTransitionCell (L : ℝ) (j : Bool × ModulationTriple) (a b c : ℕ) :
    MeasurableSet (annularTransitionCell L j a b c) :=
  measurableSet_periodicTransitionCell L ∅ ∅ MeasurableSet.empty MeasurableSet.empty j a b c

noncomputable def annularTransitionRun (K : Finset ℤ) (cutoff r L : ℝ) (u : Velocity) (S : Finset ℕ)
    (j : Bool × ModulationTriple) (q : ℝ) : ℝ :=
  ∫ t in r..q, (periodicDyadicConvectionAnalysisSum S (annularMixedCutoffSignals K cutoff u t j.1)
    (fun a b c => (annularTransitionCell L j a b c).indicator (fun _ => 1))).re

/-- The transposed test for the same transition selector, on the two
    differentiated input slots and with the localized velocity frozen in
    the output slot. -/
noncomputable def annularTransitionSourceTest (K : Finset ℤ) (cutoff scale L : ℝ) (u : Velocity)
    (S : Finset ℕ) (j : Bool × ModulationTriple) (t : ℝ) :=
  let D := annularCutoffModes cutoff
  let hD₀ := zero_notMem_annularCutoffModes cutoff
  let a := annularVisitSoftUnionMask K
  let ha := annularVisitSoftUnionMask_measurable K
  let ha₁ := annularVisitSoftUnionMask_abs_le_one K
  let v := periodicLerayLocalizedSectionSignal D hD₀ a ha ha₁ (annularCutoffVelocityModes cutoff u t)
  let I := D.product (Finset.univ : Finset (Fin 3))
  finitePeriodicSourceTest scale (I.product I) (periodicMixedSourceKernel S D hD₀ a ha ha₁ v j.1
    (fun a b c => (annularTransitionCell L j a b c).indicator (fun _ => 1)))

/-- A cell crossing either charges the requested amount on its physical
    interval or detects a large transposed test before that crossing ends. -/
theorem SolvesOn.annularTransitionRun_payment_or_largeSourceTest {T ν r s scale cutoff L floor δ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (hfloor : 0 < floor) (hδ : 0 < δ) (base : Space)
    (K : Finset ℤ) (S : Finset ℕ) (j : Bool × ModulationTriple)
    (hcharge : δ ≤ |annularTransitionRun K cutoff r L u S j s|) :
    floor ≤ (dissipationMeasure T ν base u (Ioc r s)).toReal ∨
      ∃ t ∈ Ioc r s, ν * scale * δ / floor < ‖annularTransitionSourceTest K cutoff scale L u S j t‖ := by
  classical
  by_contra! h
  let A := ν * scale * δ / floor
  have hA : 0 < A := by dsimp only [A]; positivity
  let D := annularCutoffModes cutoff
  let I := Ioc (normalizedTime scale r r) (normalizedTime scale r s)
  have hG : ∀ᵐ τ ∂volume.restrict I,
      ‖annularTransitionSourceTest K cutoff scale L u S j (physicalTime scale r τ)‖ ≤ A := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    apply h.2
    have hl : physicalTime scale r (normalizedTime scale r r) < physicalTime scale r τ := by
      simpa only [physicalTime, add_comm] using
        add_lt_add_right (mul_lt_mul_of_pos_left hτ.1 (sq_pos_of_pos (inv_pos.mpr hscale))) r
    exact ⟨(physicalTime_normalizedTime hscale.ne' r r).symm.trans_lt hl,
      (physicalTime_monotone scale r hτ.2).trans_eq (physicalTime_normalizedTime hscale.ne' r s)⟩
  have hpay := hu.root_payment_of_periodicMixedRegistry_physical_charge (origin := r)
    hν hscale hr hrs hs base hA S D (zero_notMem_annularCutoffModes cutoff)
    (annularVisitSoftUnionMask K) (annularVisitSoftUnionMask_measurable K) (annularVisitSoftUnionMask_abs_le_one K)
    j.1 (fun a b c => (annularTransitionCell L j a b c).indicator (fun _ => 1))
    (fun a b c => measurable_const.indicator (measurableSet_annularTransitionCell L j a b c))
    (fun a b c z => norm_indicator_one_le (annularTransitionCell L j a b c) z) hG hcharge
  have hratio : ν * scale * δ / A = floor := by dsimp only [A]; field_simp
  exact (hpay.trans_lt h.1).ne hratio

private theorem SolvesOn.sum_annularTransitionRun_eq {T ν r s L : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hL : 0 ≤ L)
    (K : Finset ℤ) (cutoff : ℝ) (S : Finset ℕ) (N : ℕ) (hN : ∀ k ∈ S, k ≤ N) :
    let Tm (b : Bool) (t : ℝ) :=
      ((PeriodicConvectionCollarRegions.ofCoreExterior L b ∅ ∅ MeasurableSet.empty MeasurableSet.empty).transitionSum S
        (annularMixedCutoffSignals K cutoff u t b)).re
    (∑ j ∈ annularTransitionLabels L N, annularTransitionRun K cutoff r L u S j s) =
      (∫ t in r..s, Tm false t) + ∫ t in r..s, Tm true t := by
  intro Tm
  let M := waveBox ⌈L * periodicDyadicScale (N : ℤ)⌉₊
  let J := M.product (M.product M)
  let work (j : Bool × ModulationTriple) (t : ℝ) :=
    (periodicDyadicConvectionAnalysisSum S (annularMixedCutoffSignals K cutoff u t j.1)
      (fun a b c => (annularTransitionCell L j a b c).indicator (fun _ => 1))).re
  have hsum (b : Bool) : (∑ j ∈ J, ∫ t in r..s, work (b, j) t) = ∫ t in r..s, Tm b t := by
    rw [← intervalIntegral.integral_finset_sum]
    · apply intervalIntegral.integral_congr
      intro t _
      symm
      change ((PeriodicConvectionCollarRegions.ofCoreExterior L b ∅ ∅ MeasurableSet.empty MeasurableSet.empty).transitionSum S
        (annularMixedCutoffSignals K cutoff u t b)).re = _
      rw [PeriodicConvectionCollarRegions.ofCoreExterior_transitionSum_eq_modulation_cells hL b ∅ ∅
        MeasurableSet.empty MeasurableSet.empty S N hN, Complex.re_sum]
      rfl
    · intro j _
      exact hu.intervalIntegrable_annularMixedCutoff hr hrs hs K cutoff S b _
        (fun a l c => measurable_const.indicator (measurableSet_annularTransitionCell L (b, j) a l c))
        (fun a l c z => norm_indicator_one_le (annularTransitionCell L (b, j) a l c) z)
  change (∑ j ∈ (Finset.univ : Finset Bool).product J, ∫ t in r..s, work j t) = _
  refine (Finset.sum_product Finset.univ J (fun j => ∫ t in r..s, work j t)).trans ?_
  rw [show (Finset.univ : Finset Bool) = {false, true} by decide]
  simp only [hsum]
  exact Finset.sum_pair (by decide : false ≠ true)

/-- The retained work, tolerance budget, and earliest actual hit of the
    finite near-relation registry on a physical block. -/
def AnnularTransitionCrossing (K : Finset ℤ) (cutoff r s charge : ℝ) (u : Velocity) : Prop :=
  ∃ (S : Finset ℕ) (N : ℕ) (L δ : ℝ), (∀ k ∈ S, k ≤ N) ∧ 0 < L ∧ 0 < δ ∧
    let J := annularTransitionLabels L N
    let run := annularTransitionRun K cutoff r L u S
    (J.card : ℝ) * δ ≤ charge / 4 ∧
      (charge / 2 < -(∑ j ∈ J, run j s)) ∧
      ∃ j ∈ J, ∃ q ∈ Ioo r s, |run j q| = δ ∧ ∀ i ∈ J, ∀ t ∈ Ico r q, |run i t| < δ

/-- A signed cutoff charge produces an actual first crossing in the finite
    registry of the two mixed terms. The selector is on the near relation,
    and the sum of the tolerances is smaller than the retained charge. -/
theorem SolvesOn.exists_annularVisit_transition_crossing {T ν scale origin ratio r s d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hd : 0 < d)
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : 0 ∉ E)
    (hK : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (hED : E ⊆ annularCutoffModes (ratio * scale))
    (hcharge : d ≤ -(∫ τ in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
      normalizedLowInputPairing E scale origin ratio u (annularVisitNormalizedTest K E scale origin u) τ).re) :
    AnnularTransitionCrossing K (ratio * scale) r s (d / scale) u := by
  classical
  let ε := d / (4 * scale)
  have hε : 0 < ε := div_pos hd (by positivity)
  obtain ⟨S, hwork⟩ := hu.integral_annularVisit_lowInput_eq_mixedCutoff hν hu₀ hmean
    hscale hr hs K E hE₀ hK hED
  obtain ⟨L, hL, herror⟩ := hu.exists_annularMixedCutoff_near_error hr hrs hs hε K (ratio * scale) S
  let N := S.sup id
  have hN (k : ℕ) (hk : k ∈ S) : k ≤ N := by
    change id k ≤ S.sup id
    exact Finset.le_sup hk
  let J := annularTransitionLabels L N
  let run := annularTransitionRun K (ratio * scale) r L u S
  let δ := ε / ((J.card : ℝ) + 1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have htol : (J.card : ℝ) * δ ≤ ε := by
    calc
      _ ≤ ((J.card : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = _ := by dsimp only [δ]; field_simp
  let A (b : Bool) := ∫ t in r..s, (periodicDyadicConvectionAnalysisSum S
    (annularMixedCutoffSignals K (ratio * scale) u t b) (fun _ _ _ _ => 1)).re
  let Y (b : Bool) := ∫ t in r..s,
    ((PeriodicConvectionCollarRegions.ofCoreExterior L b ∅ ∅ MeasurableSet.empty MeasurableSet.empty).transitionSum S
      (annularMixedCutoffSignals K (ratio * scale) u t b)).re
  have hmix : d / scale ≤ -(A false + A true) := by
    rw [hwork s ⟨hrs, le_rfl⟩] at hcharge
    change d ≤ -(scale * (A false + A true)) at hcharge
    exact (div_le_iff₀ hscale).mpr (by linarith only [hcharge])
  have hdiff (b : Bool) : -ε < A b - Y b := (abs_lt.mp (herror b s ⟨hrs, le_rfl⟩)).1
  have hsum : (∑ j ∈ J, run j s) = Y false + Y true :=
    hu.sum_annularTransitionRun_eq hr hrs hs hL.le K (ratio * scale) S N hN
  have hsign : d / (2 * scale) < -(∑ j ∈ J, run j s) := by
    rw [hsum, show d / (2 * scale) = 2 * ε by dsimp only [ε]; ring]
    rw [show d / scale = 4 * ε by dsimp only [ε]; ring] at hmix
    linarith only [hmix, hdiff false, hdiff true]
  refine ⟨S, N, L, δ, hN, hL, hδ, htol.trans_eq ?_, lt_of_eq_of_lt ?_ hsign, ?_⟩
  · dsimp only [ε]
    ring
  · ring
  have hbad : ∃ j ∈ J, δ < |run j s| := by
    by_contra! h
    have hsmall : |∑ j ∈ J, run j s| ≤ ε :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)).trans
        (by simpa only [Finset.sum_const, nsmul_eq_mul] using htol)
    have hpos := (neg_le_abs (∑ j ∈ J, run j s)).trans hsmall
    rw [show d / (2 * scale) = 2 * ε by dsimp only [ε]; ring] at hsign
    linarith only [hpos, hsign, hε]
  have hcont (j : Bool × ModulationTriple) : ContinuousOn (run j) (Icc r s) :=
    continuousOn_integral_periodicDyadicConvectionAnalysisSum hrs S _
      (fun i k => hu.continuousOn_annularMixedCutoffSignals hr hs K (ratio * scale) j.1 i k) _
      (fun a b c => measurable_const.indicator (measurableSet_annularTransitionCell L j a b c))
      (fun a b c z => norm_indicator_one_le (annularTransitionCell L j a b c) z)
  have hreset (j : Bool × ModulationTriple) : run j r = 0 := intervalIntegral.integral_same
  exact exists_first_registry_crossing_of_strict_terminal hrs J run (fun _ => δ)
    (fun _ _ => hδ) (fun j _ => hcont j) (fun j _ => hreset j) hbad

/-- A recurrent shell on the small-dissipation tail supplies an above-tolerance
    near-relation interaction before its annular energy crossing, hence
    before every marked terminal visit. -/
theorem SolvesOn.recurrent_annular_transition_crossing_after_reset {T ν R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {base : Space} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0) (hR : 1 < R)
    (w : ℕ → AnnularCoreStoppingInterval (T := T) (ν := ν) u base)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) atTop atTop)
    (hright : Tendsto (fun n => (w n).paid.right) atTop (𝓝 T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop) :
    let scale (n : ℕ) := (w n).paid.scale
    let Λ (k : ℕ) := R ^ shell k * scale (roots k)
    let d := (annularFourierFrontier ν) ^ 2 / (8 * R) / 2
    ∃ r ∈ Ico 0 T, ∀ N : ℕ, ∀ᶠ k in atTop, ∃ J : Finset ℕ,
      (↑J : Set ℕ) = RelativeShell scale R (roots k) (shell k) ∧ N ≤ J.card ∧
      ∃ q ∈ Ioo r T, (∀ j ∈ J, q ≤ (w j).paid.right) ∧
        AnnularTransitionCrossing (annularVisitBands w J)
          (16 * R * Real.sqrt (Λ k) * Λ k) r q (d / Λ k) u := by
  classical
  intro scale Λ d
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hd : 0 < d := div_pos (div_pos (sq_pos_of_pos (annularFourierFrontier_pos hν)) (by positivity)) (by norm_num)
  obtain ⟨r, hr, htail⟩ := hu.recurrent_annular_lowInput_after_small_dissipation_reset
    hν hR w hchrono hscale hright roots shell hroots hvisit
  have hΛ (k : ℕ) : scale (roots k) ≤ Λ k :=
    le_mul_of_one_le_left (w (roots k)).paid.scalePositive.le (one_le_pow₀ hR.le)
  have hOne : ∀ᶠ k in atTop, 1 ≤ Λ k :=
    (tendsto_atTop.mp (hscale.comp hroots.tendsto_atTop) 1).mono fun k hk => hk.trans (hΛ k)
  refine ⟨r, hr, fun N => ?_⟩
  filter_upwards [htail N, hOne] with k hk hΛone
  obtain ⟨J, hJ, hcard, q, hq, hmarked, _, _, hcharge⟩ := hk
  let K := annularVisitBands w J
  let E := K.biUnion periodicDyadicBandModes
  have hE (l : ℤ) (hl : l ∈ K) : periodicDyadicBandModes l ⊆ E :=
    fun n hn => Finset.mem_biUnion.mpr ⟨l, hl, hn⟩
  have hE₀ : 0 ∉ E := by
    intro h
    obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp h
    exact periodicDyadicBandModes_zero_notMem l hl
  have hJscale (j : ℕ) (hj : j ∈ J) : Λ k ≤ scale j ∧ scale j ≤ R * Λ k := by
    have hj' : j ∈ RelativeShell scale R (roots k) (shell k) := by rw [← hJ]; exact hj
    exact ⟨hj'.2.1, by simpa only [Λ, pow_succ', mul_assoc] using hj'.2.2.le⟩
  have hΛpos := zero_lt_one.trans_le hΛone
  have hsqrt : 1 ≤ Real.sqrt (Λ k) :=
    (Real.le_sqrt zero_le_one hΛpos.le).mpr (by simpa using hΛone)
  have hcut : E ⊆ annularCutoffModes (16 * R * Real.sqrt (Λ k) * Λ k) := by
    intro n hn
    refine mem_annularCutoffModes.mpr ⟨fun h => hE₀ (h ▸ hn), ?_⟩
    obtain ⟨l, hl, hn'⟩ := Finset.mem_biUnion.mp hn
    have hf := (mem_periodicDyadicBandModes.mp hn').2.le
    have hband := (annularVisitBands_scale_bounds w hJscale hl).2
    calc
      _ ≤ 8 * R * Λ k := by linarith only [hf, hband]
      _ ≤ (16 * R) * Λ k := mul_le_mul_of_nonneg_right (by linarith only [hRpos]) hΛpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hsqrt) hΛpos.le
  exact ⟨J, hJ, hcard, q, hq, hmarked,
    hu.exists_annularVisit_transition_crossing hν hu₀ hmean hΛpos hr.1 hq.1.le hq.2 hd K E hE₀ hE hcut hcharge⟩

end NavierStokes
