import PeriodicConvectionWorkBounds

/-!
# High-input interactions with low output shells

The exact Fourier support forces the second high input whenever a
selected interaction has low output and an input far above the cutoff.
The two input gradient weights then give inverse-square decay even for
signed phase-space selectors.
-/

open MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

/-- The absolute bound for a single selected triple puts its entire
    scale factor on the output band. -/
theorem norm_periodicDyadicSelectedConvectionForm_le_output_scale :
    ∃ C ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) → ∀ (e : Fin 3 → ComplexVelocity)
      (F : Fin 3 → PeriodicPhaseL2) (w : PacketTriple → ℂ), (∀ z, ‖w z‖ ≤ 1) →
      let R := periodicDyadicScale (k 2)
      ‖periodicDyadicSelectedConvectionForm k e F w‖ ≤
        C * (R ^ 2 * Real.sqrt R) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) * (‖F 0‖ * ‖F 1‖ * ‖F 2‖) := by
  obtain ⟨C, hC, h⟩ := enorm_integral_periodicDyadicConvection_selected_le 0
  refine ⟨C, hC, ?_⟩
  intro k hk e F w hw R
  have htail (z : PacketTriple) :
      ¬ periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 < 0 :=
    not_lt_of_ge (periodicDyadicConvectionPhaseDistance_nonneg k ![z.1, z.2.1, z.2.2])
  have hbound := h k hk e F le_rfl w hw (fun z hz => (htail z hz).elim)
  simp only [pow_zero, div_one] at hbound
  have hW := periodicDyadicConvectionSliceWeight_le_output k e
  have hcoef : 0 ≤ C * periodicDyadicConvectionSliceWeight k e :=
    mul_nonneg hC (periodicDyadicConvectionSliceWeight_nonneg k e)
  have hreal : ‖periodicDyadicSelectedConvectionForm k e F w‖ ≤
      (C * periodicDyadicConvectionSliceWeight k e) * (‖F 0‖ * ‖F 1‖ * ‖F 2‖) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul hcoef,
      ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ENNReal.ofReal_mul (norm_nonneg _)]
    simp only [ofReal_norm]
    exact hbound
  exact hreal.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hC)
      (by positivity : 0 ≤ ‖F 0‖ * ‖F 1‖ * ‖F 2‖))

private theorem sum_inv_dyadicScale_le_of_le (S : Finset ℕ) (cut : ℕ)
    (hS : ∀ k ∈ S, cut ≤ k) : (∑ k ∈ S, ((2 : ℝ) ^ k)⁻¹) ≤ 2 * ((2 : ℝ) ^ cut)⁻¹ := by
  let n := S.sup id + 1
  have hsub : S ⊆ Finset.Ico cut n := fun k hk => Finset.mem_Ico.mpr
    ⟨hS k hk, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
  have hgeom := summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  calc
    _ ≤ ∑ k ∈ Finset.Ico cut n, ((2 : ℝ) ^ k)⁻¹ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    _ = ((2 : ℝ) ^ cut)⁻¹ * ∑ j ∈ Finset.range (n - cut), ((2 : ℝ)⁻¹) ^ j := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      simp only [pow_add, mul_inv_rev, ← inv_pow, mul_comm]
    _ ≤ ((2 : ℝ) ^ cut)⁻¹ * ∑' j, ((2 : ℝ)⁻¹) ^ j :=
      mul_le_mul_of_nonneg_left (hgeom.sum_le_tsum _ (fun j _ => by positivity)) (by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)]; norm_num; ring

private theorem sum_shellNorm_le_of_high {X : ℝ} (hX : 0 ≤ X) (S : Finset ℕ) (cut : ℕ)
    (b : ℕ → ℝ) (hS : ∀ k ∈ S, cut ≤ k)
    (hcap : ∀ k ∈ S, (2 : ℝ) ^ k * b k ≤ X) :
    ∑ k ∈ S, b k ≤ 2 * ((2 : ℝ) ^ cut)⁻¹ * X := by
  calc
    _ ≤ ∑ k ∈ S, ((2 : ℝ) ^ k)⁻¹ * X := by
      exact Finset.sum_le_sum fun k hk => (le_inv_mul_iff₀ (pow_pos (by norm_num) _)).mpr (hcap k hk)
    _ = (∑ k ∈ S, ((2 : ℝ) ^ k)⁻¹) * X := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_inv_dyadicScale_le_of_le S cut hS) hX

private theorem sum_outputScale_le (S : Finset ℕ) {P : ℝ} (hP : 0 ≤ P)
    (hS : ∀ c ∈ S, (2 : ℝ) ^ c ≤ P) :
    (∑ c ∈ S, ((2 : ℝ) ^ c) ^ 2 * Real.sqrt ((2 : ℝ) ^ c)) ≤ 2 * (P ^ 2 * Real.sqrt P) := by
  classical
  by_cases hs : S.Nonempty
  · let n := S.max' hs
    have hn := hS n (Finset.max'_mem S hs)
    have hsum : (∑ c ∈ S, (2 : ℝ) ^ c) ≤ 2 * P := by
      calc
        _ ≤ ∑ c ∈ Finset.range (n + 1), (2 : ℝ) ^ c := Finset.sum_le_sum_of_subset_of_nonneg
          (fun c hc => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S c hc))) (fun c _ _ => by positivity)
        _ = (2 : ℝ) ^ (n + 1) - 1 := by rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
        _ ≤ _ := by rw [pow_succ]; linarith only [hn]
    calc
      _ ≤ ∑ c ∈ S, (2 : ℝ) ^ c * (P * Real.sqrt P) := by
        apply Finset.sum_le_sum
        intro c hc
        rw [pow_two, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hS c hc) (Real.sqrt_le_sqrt (hS c hc))
          (Real.sqrt_nonneg _) hP) (by positivity)
      _ = (∑ c ∈ S, (2 : ℝ) ^ c) * (P * Real.sqrt P) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    positivity

/-- High input shell norms sum with one inverse frequency and one
    derivative of the finite section. -/
theorem sum_norm_periodicDyadicUnmaskedShellCoefficients_le_of_high
    (S : Finset ℕ) (D : Finset WaveVector) (c : WaveVector → ℂ) (cut : ℕ)
    (hS : ∀ k ∈ S, cut ≤ k) :
    (∑ k ∈ S, ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖) ≤
      2 * ((2 : ℝ) ^ cut)⁻¹ * Real.sqrt (∑ n ∈ D, (frequencyMagnitude n * ‖c n‖) ^ 2) := by
  refine sum_shellNorm_le_of_high (Real.sqrt_nonneg _) S cut
    (fun k => ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖) hS ?_
  intro k _
  have h := sum_periodicDyadicWeightedCoefficient_norm_sq_le ({(k : ℤ)} : Finset ℤ) D c 1
  simp only [Finset.sum_singleton, periodicDyadicScale, zpow_natCast, pow_one] at h
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr h

/-- The output-weighted shell sum uses the upper output scale and the
    unweighted energy of the finite section. -/
theorem sum_outputScale_mul_norm_periodicDyadicUnmaskedShellCoefficients_le
    (S : Finset ℕ) (D : Finset WaveVector) (c : WaveVector → ℂ) {P : ℝ} (hP : 0 ≤ P)
    (hS : ∀ k ∈ S, (2 : ℝ) ^ k ≤ P) :
    (∑ k ∈ S, ((2 : ℝ) ^ k) ^ 2 * Real.sqrt ((2 : ℝ) ^ k) *
      ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖) ≤
      2 * (P ^ 2 * Real.sqrt P) * Real.sqrt (∑ n ∈ D, ‖c n‖ ^ 2) := by
  let X := Real.sqrt (∑ n ∈ D, ‖c n‖ ^ 2)
  have hx (k : ℕ) : ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖ ≤ X := by
    have h := sum_periodicDyadicWeightedCoefficient_norm_sq_le ({(k : ℤ)} : Finset ℤ) D c 0
    simp only [Finset.sum_singleton, pow_zero, one_mul] at h
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr h
  calc
    _ ≤ ∑ k ∈ S, ((2 : ℝ) ^ k) ^ 2 * Real.sqrt ((2 : ℝ) ^ k) * X :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hx k) (by positivity)
    _ = (∑ k ∈ S, ((2 : ℝ) ^ k) ^ 2 * Real.sqrt ((2 : ℝ) ^ k)) * X :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_outputScale_le S hP hS) (Real.sqrt_nonneg _)

private theorem periodicDyadicUnmaskedShellCoefficients_eq_zero_of_vanishing_modes
    (k : ℤ) (D : Finset WaveVector) (c : WaveVector → ℂ)
    (hc : ∀ n ∈ D, n ∈ periodicDyadicBandModes k → c n = 0) :
    periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c) = 0 := by
  classical
  have hband : periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k)
      (periodicModeSynthesis D c) = 0 := by
    change (∑ n ∈ periodicDyadicBandModes k,
      ((periodicDyadicBand k n : ℂ) * UnitAddTorus.mFourierCoeff (periodicModeSynthesis D c) n) •
        UnitAddTorus.mFourierBasis n) = 0
    apply Finset.sum_eq_zero
    intro n hn
    rw [mFourierCoeff_periodicModeSynthesis]
    by_cases hd : n ∈ D
    · simp [hd, hc n hd hn]
    · simp [hd]
  unfold periodicDyadicUnmaskedShellCoefficients
  rw [hband, map_zero]

/-- Frequencies above the input cutoff give the inverse-scale bound on
    any common shell list, with below-cutoff shell coefficients vanishing. -/
theorem sum_norm_periodicDyadicUnmaskedShellCoefficients_le_of_frequency_lower
    (S : Finset ℕ) (D : Finset WaveVector) (c : WaveVector → ℂ) (cut : ℕ)
    (hc : ∀ n ∈ D, c n ≠ 0 → 4 * (2 : ℝ) ^ cut ≤ frequencyMagnitude n) :
    (∑ k ∈ S, ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖) ≤
      2 * ((2 : ℝ) ^ cut)⁻¹ * Real.sqrt (∑ n ∈ D, (frequencyMagnitude n * ‖c n‖) ^ 2) := by
  let S' := S.filter fun k => cut ≤ k
  have hsmall (k : ℕ) (hk : k < cut) :
      periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c) = 0 := by
    apply periodicDyadicUnmaskedShellCoefficients_eq_zero_of_vanishing_modes k D c
    intro n hn hkn
    by_contra hne
    have hupper := (mem_periodicDyadicBandModes.mp hkn).2
    have hscale : periodicDyadicScale k ≤ (2 : ℝ) ^ cut := by
      rw [periodicDyadicScale, zpow_natCast]
      exact pow_le_pow_right₀ (by norm_num) hk.le
    exact (not_lt_of_ge (hc n hn hne)) (hupper.trans_le (mul_le_mul_of_nonneg_left hscale (by norm_num)))
  have heq : (∑ k ∈ S', ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖) =
      ∑ k ∈ S, ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖ :=
    Finset.sum_subset (Finset.filter_subset _ _) fun k hk hn => by
      rw [hsmall k (lt_of_not_ge fun hk' => hn (Finset.mem_filter.mpr ⟨hk, hk'⟩)), norm_zero]
  rw [← heq]
  exact sum_norm_periodicDyadicUnmaskedShellCoefficients_le_of_high S' D c cut
    (fun _ hk => (Finset.mem_filter.mp hk).2)

/-- Frequencies within an output cap give the weighted output bound on
    any common shell list. -/
theorem sum_outputScale_mul_norm_periodicDyadicUnmaskedShellCoefficients_le_of_frequency_upper
    (S : Finset ℕ) (D : Finset WaveVector) (c : WaveVector → ℂ) {P : ℝ} (hP : 0 ≤ P)
    (hc : ∀ n ∈ D, c n ≠ 0 → frequencyMagnitude n ≤ P) :
    (∑ k ∈ S, ((2 : ℝ) ^ k) ^ 2 * Real.sqrt ((2 : ℝ) ^ k) *
      ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖) ≤
      2 * (P ^ 2 * Real.sqrt P) * Real.sqrt (∑ n ∈ D, ‖c n‖ ^ 2) := by
  let S' := S.filter fun k => (2 : ℝ) ^ k ≤ P
  have hlarge (k : ℕ) (hk : P < (2 : ℝ) ^ k) :
      periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c) = 0 := by
    apply periodicDyadicUnmaskedShellCoefficients_eq_zero_of_vanishing_modes k D c
    intro n hn hkn
    by_contra hne
    have hlower := (mem_periodicDyadicBandModes.mp hkn).1
    rw [periodicDyadicScale, zpow_natCast] at hlower
    exact (not_lt_of_ge (hc n hn hne)) (hk.trans hlower)
  have heq : (∑ k ∈ S', ((2 : ℝ) ^ k) ^ 2 * Real.sqrt ((2 : ℝ) ^ k) *
      ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖) =
      ∑ k ∈ S, ((2 : ℝ) ^ k) ^ 2 * Real.sqrt ((2 : ℝ) ^ k) *
        ‖periodicDyadicUnmaskedShellCoefficients k (periodicModeSynthesis D c)‖ :=
    Finset.sum_subset (Finset.filter_subset _ _) fun k hk hn => by
      rw [hlarge k (lt_of_not_ge fun hk' => hn (Finset.mem_filter.mpr ⟨hk, hk'⟩)), norm_zero, mul_zero]
  rw [← heq]
  exact sum_outputScale_mul_norm_periodicDyadicUnmaskedShellCoefficients_le S' D c hP
    (fun _ hk => (Finset.mem_filter.mp hk).2)

/-- Select precisely the shell triples with at least one input above the
    enlarged cutoff. The output list is kept independent of the input list. -/
noncomputable def periodicHighInputAnalysisBox (S O : Finset ℕ) (cut : ℕ)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) : ℂ :=
  periodicDyadicConvectionAnalysisBox S S O f (fun a b c z => if cut + 2 < max a b then w a b c z else 0)

theorem periodicHighInputAnalysisBox_eq_analysisSum {S O : Finset ℕ} (hO : O ⊆ S) (cut : ℕ)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) :
    periodicHighInputAnalysisBox S O cut f w = periodicDyadicConvectionAnalysisSum S f
      (fun a b c z => if c ∈ O ∧ cut + 2 < max a b then w a b c z else 0) := by
  unfold periodicHighInputAnalysisBox periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_subset hO]
  · exact Finset.sum_congr rfl fun c hc => by simp only [hc, true_and]
  · intro c _ hc
    simp [periodicDyadicSelectedConvectionForm, hc]

/-- The input cutoff may depend on the output shell. Its two selectors
    partition the same signed work. -/
theorem periodicDyadicConvectionAnalysisBox_split_inputs (S O : Finset ℕ) (cut : ℕ → ℕ)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) :
    periodicDyadicConvectionAnalysisBox S S O f w =
      periodicDyadicConvectionAnalysisBox S S O f (fun a b c z => if cut c + 2 < max a b then w a b c z else 0) +
      periodicDyadicConvectionAnalysisBox S S O f (fun a b c z => if max a b ≤ cut c + 2 then w a b c z else 0) := by
  unfold periodicDyadicConvectionAnalysisBox
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases h : max a b ≤ cut c + 2
  · simp only [if_pos h, if_neg (not_lt_of_ge h), periodicDyadicSelectedConvectionForm, zero_mul, integral_zero, zero_add]
  · simp only [if_neg h, if_pos (lt_of_not_ge h), periodicDyadicSelectedConvectionForm, zero_mul, integral_zero, add_zero]

theorem periodicDyadicConvectionAnalysisBox_eq_high_add_low (S O : Finset ℕ) (cut : ℕ)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) :
    periodicDyadicConvectionAnalysisBox S S O f w = periodicHighInputAnalysisBox S O cut f w +
      periodicDyadicConvectionAnalysisBox S S O f (fun a b c z => if max a b ≤ cut + 2 then w a b c z else 0) :=
  periodicDyadicConvectionAnalysisBox_split_inputs S O (fun _ => cut) f w

set_option maxHeartbeats 1900000 in
/-- With output shells at or below `cut`, high input work pays two input
    derivative weights. The estimate is uniform over the input shell list
    and the bounded phase-space selector. -/
theorem norm_periodicHighInputAnalysisBox_le :
    ∃ C ≥ (0 : ℝ), ∀ (S O : Finset ℕ) (cut : ℕ) {P : ℝ}, 0 ≤ P →
      (∀ c ∈ O, c ≤ cut ∧ (2 : ℝ) ^ c ≤ P) →
      ∀ (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ a b c z, ‖w a b c z‖ ≤ 1) → ∀ {X Y Z : ℝ}, 0 ≤ X → 0 ≤ Y → 0 ≤ Z →
      (∀ i, ∑ a ∈ S, ((2 : ℝ) ^ a * ‖periodicDyadicUnmaskedShellCoefficients a (f 0 i)‖) ^ 2 ≤ X ^ 2) →
      (∀ j, ∑ b ∈ S, ((2 : ℝ) ^ b * ‖periodicDyadicUnmaskedShellCoefficients b (f 1 j)‖) ^ 2 ≤ Y ^ 2) →
      (∀ l c, c ∈ O → ‖periodicDyadicUnmaskedShellCoefficients c (f 2 l)‖ ≤ Z) →
      ‖periodicHighInputAnalysisBox S O cut f w‖ ≤ C * (P ^ 2 * Real.sqrt P) * ((2 : ℝ) ^ cut)⁻¹ ^ 2 * X * Y * Z := by
  obtain ⟨C, hC, hform⟩ := norm_periodicDyadicSelectedConvectionForm_le_output_scale
  refine ⟨216 * C, by positivity, ?_⟩
  intro S O cut P hP hO f w hw X Y Z hX hY hZ hf hg hh
  let High := S.filter (fun a => cut < a)
  let F (i j : Fin 3) (a : ℕ) := periodicDyadicUnmaskedShellCoefficients a (f i j)
  let e (i j l : Fin 3) : Fin 3 → ComplexVelocity := ![Pi.single i 1, Pi.single j 1, Pi.single l 1]
  let T (i j l : Fin 3) (a b c : ℕ) := periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)]
    (e i j l) ![F 0 i a, F 1 j b, F 2 l c] (fun z => if cut + 2 < max a b then w a b c z else 0)
  have hzero (i j l : Fin 3) (a b c : ℕ) (hc : c ≤ cut) (h : a ≤ cut ∨ b ≤ cut) : T i j l a b c = 0 := by
    unfold T periodicDyadicSelectedConvectionForm
    apply integral_eq_zero_of_ae
    filter_upwards with z
    by_cases hsel : cut + 2 < max a b
    · have hgap : max (b : ℤ) (c : ℤ) + 3 ≤ (a : ℤ) ∨ max (a : ℤ) (c : ℤ) + 3 ≤ (b : ℤ) := by
        rcases h with ha | hb
        · right
          have : max a c + 3 ≤ b := by omega
          exact_mod_cast this
        · left
          have : max b c + 3 ≤ a := by omega
          exact_mod_cast this
      change (if cut + 2 < max a b then w a b c z else 0) *
        (periodicDyadicConvectionKernel (a : ℤ) (b : ℤ) (c : ℤ)
          z.1 z.2.1 z.2.2 (e i j l 0) (e i j l 1) (e i j l 2) * _) = 0
      rw [periodicDyadicConvectionKernel_eq_zero_of_scale_gap (hgap.elim Or.inl (fun x => Or.inr (Or.inl x))),
        zero_mul, mul_zero]
    · simp only [if_neg hsel, zero_mul, Pi.zero_apply]
  have hsingle (i : Fin 3) : ‖(Pi.single i (1 : ℂ) : ComplexVelocity)‖ = 1 := by rw [Pi.norm_single, norm_one]
  have hterm (i j l : Fin 3) (a b c : ℕ) (hc : c ∈ O) :
      ‖T i j l a b c‖ ≤ (C * (((2 : ℝ) ^ c) ^ 2 * Real.sqrt ((2 : ℝ) ^ c))) *
        (‖F 0 i a‖ * ‖F 1 j b‖) * Z := by
    have hk : ∀ n : Fin 3, 0 ≤ (![↑a, ↑b, ↑c] : Fin 3 → ℤ) n := by
      intro n
      fin_cases n <;> exact Int.natCast_nonneg _
    have hnorm (z : PacketTriple) : ‖if cut + 2 < max a b then w a b c z else 0‖ ≤ 1 := by
      split_ifs
      · exact hw a b c z
      · simp
    have ht := hform _ hk (e i j l) ![F 0 i a, F 1 j b, F 2 l c] _ hnorm
    have ht' : ‖T i j l a b c‖ ≤ (C * (((2 : ℝ) ^ c) ^ 2 * Real.sqrt ((2 : ℝ) ^ c))) *
        (‖F 0 i a‖ * ‖F 1 j b‖ * ‖F 2 l c‖) := by
      change ‖T i j l a b c‖ ≤ C * (periodicDyadicScale (c : ℤ) ^ 2 * Real.sqrt (periodicDyadicScale (c : ℤ))) *
        (‖(Pi.single i 1 : ComplexVelocity)‖ * ‖(Pi.single j 1 : ComplexVelocity)‖ * ‖(Pi.single l 1 : ComplexVelocity)‖) *
        (‖F 0 i a‖ * ‖F 1 j b‖ * ‖F 2 l c‖) at ht
      simpa only [hsingle, mul_one, periodicDyadicScale, zpow_natCast] using ht
    have hp : 0 ≤ C * (((2 : ℝ) ^ c) ^ 2 * Real.sqrt ((2 : ℝ) ^ c)) * (‖F 0 i a‖ * ‖F 1 j b‖) := by positivity
    have hv : ‖F 2 l c‖ ≤ Z := hh l c hc
    exact ht'.trans (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hv hp))
  have hIn (i j : Fin 3) :
      (∑ a ∈ High, ‖F 0 i a‖) ≤ 2 * ((2 : ℝ) ^ cut)⁻¹ * X ∧
      (∑ b ∈ High, ‖F 1 j b‖) ≤ 2 * ((2 : ℝ) ^ cut)⁻¹ * Y := by
    refine ⟨sum_shellNorm_le_of_high hX High cut _ ?_ ?_, sum_shellNorm_le_of_high hY High cut _ ?_ ?_⟩
    · exact fun a ha => (Finset.mem_filter.mp ha).2.le
    · intro a ha
      exact le_of_sq_le_sq ((Finset.single_le_sum (fun b _ => sq_nonneg ((2 : ℝ) ^ b * ‖F 0 i b‖))
        (Finset.mem_filter.mp ha).1).trans (hf i)) hX
    · exact fun b hb => (Finset.mem_filter.mp hb).2.le
    · intro b hb
      exact le_of_sq_le_sq ((Finset.single_le_sum (fun a _ => sq_nonneg ((2 : ℝ) ^ a * ‖F 1 j a‖))
        (Finset.mem_filter.mp hb).1).trans (hg j)) hY
  have hone (i j l : Fin 3) : ‖∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ O, T i j l a b c‖ ≤
      (8 * C) * (P ^ 2 * Real.sqrt P) * ((2 : ℝ) ^ cut)⁻¹ ^ 2 * X * Y * Z := by
    let output (c : ℕ) := ((2 : ℝ) ^ c) ^ 2 * Real.sqrt ((2 : ℝ) ^ c)
    have hsupport (a b : ℕ) (h : a ∉ High ∨ b ∉ High) (ha : a ∈ S) (hb : b ∈ S) :
        ∑ c ∈ O, ‖T i j l a b c‖ = 0 := by
      have hc : a ≤ cut ∨ b ≤ cut := h.imp (fun h => le_of_not_gt fun ht => h (Finset.mem_filter.mpr ⟨ha, ht⟩))
        (fun h => le_of_not_gt fun ht => h (Finset.mem_filter.mpr ⟨hb, ht⟩))
      exact Finset.sum_eq_zero fun c hz => by rw [hzero i j l a b c (hO c hz).1 hc, norm_zero]
    calc
      _ ≤ ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ O, ‖T i j l a b c‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
      _ = ∑ a ∈ High, ∑ b ∈ High, ∑ c ∈ O, ‖T i j l a b c‖ := by
        rw [← Finset.sum_subset (Finset.filter_subset _ _ : High ⊆ S)
          (fun a ha hn => Finset.sum_eq_zero fun b hb => hsupport a b (Or.inl hn) ha hb)]
        exact Finset.sum_congr rfl fun a ha =>
          (Finset.sum_subset (Finset.filter_subset _ _ : High ⊆ S)
            (fun b hb hn => hsupport a b (Or.inr hn) ((Finset.mem_filter.mp ha).1) hb)).symm
      _ ≤ ∑ a ∈ High, ∑ b ∈ High, ∑ c ∈ O, C * output c * (‖F 0 i a‖ * ‖F 1 j b‖) * Z :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c hc => hterm i j l a b c hc
      _ = ∑ a ∈ High, ∑ b ∈ High, (C * (∑ c ∈ O, output c) * Z) * (‖F 0 i a‖ * ‖F 1 j b‖) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        calc
          _ = ∑ c ∈ O, output c * (C * Z * (‖F 0 i a‖ * ‖F 1 j b‖)) := Finset.sum_congr rfl fun c _ => by ring
          _ = _ := by rw [← Finset.sum_mul]; ring
      _ = C * (∑ c ∈ O, output c) * (∑ a ∈ High, ‖F 0 i a‖) * (∑ b ∈ High, ‖F 1 j b‖) * Z := by
        simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      _ ≤ C * (2 * (P ^ 2 * Real.sqrt P)) * (2 * ((2 : ℝ) ^ cut)⁻¹ * X) *
          (2 * ((2 : ℝ) ^ cut)⁻¹ * Y) * Z := by
        gcongr
        · exact sum_outputScale_le O hP (fun c hc => (hO c hc).2)
        · exact (hIn i j).1
        · exact (hIn i j).2
      _ = _ := by ring
  change ‖∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ O, T i j l a b c‖ ≤ _
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ‖∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ O, T i j l a b c‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _l : Fin 3,
      (8 * C) * (P ^ 2 * Real.sqrt P) * ((2 : ℝ) ^ cut)⁻¹ ^ 2 * X * Y * Z :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hone i j l
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Keep the original input cutoff on root-scale outputs. For larger
    outputs, raise it by two dyadic steps per output step. -/
def periodicInputCutoffAtOutput (root cut output : ℕ) : ℕ := cut + 2 * (output - root)

private theorem le_periodicInputCutoffAtOutput {root cut : ℕ} (hroot : root ≤ cut) (output : ℕ) :
    output ≤ periodicInputCutoffAtOutput root cut output := by
  unfold periodicInputCutoffAtOutput
  omega

private theorem sum_outputDependentHighInput_weight_le (O : Finset ℕ) (root cut : ℕ) :
    (∑ c ∈ O, (((2 : ℝ) ^ c) ^ 2 * Real.sqrt ((2 : ℝ) ^ c)) *
      ((2 : ℝ) ^ periodicInputCutoffAtOutput root cut c)⁻¹ ^ 2) ≤
      4 * ((((2 : ℝ) ^ root) ^ 2 * Real.sqrt ((2 : ℝ) ^ root)) * ((2 : ℝ) ^ cut)⁻¹ ^ 2) := by
  let P := (2 : ℝ) ^ root
  let Q := (2 : ℝ) ^ cut
  let weight (c : ℕ) := (((2 : ℝ) ^ c) ^ 2 * Real.sqrt ((2 : ℝ) ^ c)) *
    ((2 : ℝ) ^ periodicInputCutoffAtOutput root cut c)⁻¹ ^ 2
  let lower := O.filter (· ≤ root)
  let upper := O.filter (fun c => ¬ c ≤ root)
  let C := P ^ 2 * Real.sqrt P * Q⁻¹ ^ 2
  have hP : 0 < P := by dsimp only [P]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hlower : ∑ c ∈ lower, weight c ≤ 2 * C := calc
    _ = (∑ c ∈ lower, ((2 : ℝ) ^ c) ^ 2 * Real.sqrt ((2 : ℝ) ^ c)) * Q⁻¹ ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c hc
      simp only [weight, periodicInputCutoffAtOutput, Nat.sub_eq_zero_of_le (Finset.mem_filter.mp hc).2,
        mul_zero, add_zero, Q]
    _ ≤ _ := by
      have h := sum_outputScale_le lower hP.le (fun c hc => pow_le_pow_right₀ (by norm_num)
        (Finset.mem_filter.mp hc).2)
      simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg Q⁻¹)
  have hweight (c : ℕ) (hc : c ∈ upper) : weight c ≤ C * ((2 : ℝ) ^ (c - root))⁻¹ := by
    have hcr : root ≤ c := (lt_of_not_ge (Finset.mem_filter.mp hc).2).le
    let D := (2 : ℝ) ^ (c - root)
    have hD : 1 ≤ D := by dsimp only [D]; exact one_le_pow₀ (by norm_num)
    have hD₀ := zero_lt_one.trans_le hD
    have hsqrt : Real.sqrt D ≤ D := (Real.sqrt_le_left hD₀.le).mpr (by
      simpa only [pow_two] using le_mul_of_one_le_right hD₀.le hD)
    have hout : (2 : ℝ) ^ c = P * D := by dsimp only [P, D]; rw [← pow_add, Nat.add_sub_of_le hcr]
    have hcut : (2 : ℝ) ^ periodicInputCutoffAtOutput root cut c = Q * D ^ 2 := by
      dsimp only [periodicInputCutoffAtOutput, D, Q]
      rw [pow_add, mul_comm 2 (c - root), pow_mul]
    dsimp only [weight]
    rw [hout, hcut, Real.sqrt_mul hP.le]
    calc
      (P * D) ^ 2 * (Real.sqrt P * Real.sqrt D) * (Q * D ^ 2)⁻¹ ^ 2 = C * (Real.sqrt D / D ^ 2) := by
        dsimp only [C]
        field_simp [hD₀.ne', hQ.ne']
      _ ≤ C * D⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hC
        refine (div_le_div_of_nonneg_right hsqrt (sq_nonneg _)).trans_eq ?_
        field_simp [hD₀.ne']
  have hinj : Set.InjOn (fun c : ℕ => c - root) ↑upper := by
    intro c hc d hd heq
    have hcr : root < c := lt_of_not_ge (Finset.mem_filter.mp hc).2
    have hdr : root < d := lt_of_not_ge (Finset.mem_filter.mp hd).2
    change c - root = d - root at heq
    omega
  have hupper : ∑ c ∈ upper, weight c ≤ 2 * C := calc
    _ ≤ ∑ c ∈ upper, C * ((2 : ℝ) ^ (c - root))⁻¹ := Finset.sum_le_sum hweight
    _ = C * ∑ d ∈ upper.image (fun c => c - root), ((2 : ℝ) ^ d)⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ _ := by
      have h := sum_inv_dyadicScale_le_of_le (upper.image (fun c => c - root)) 0 (fun _ _ => Nat.zero_le _)
      simpa only [pow_zero, inv_one, mul_one, mul_comm C 2] using mul_le_mul_of_nonneg_left h hC
  change ∑ c ∈ O, weight c ≤ 4 * C
  rw [← Finset.sum_filter_add_sum_filter_not O (· ≤ root) weight]
  change (∑ c ∈ lower, weight c) + (∑ c ∈ upper, weight c) ≤ 4 * C
  linarith only [hlower, hupper]

set_option maxHeartbeats 2500000 in
/-- The high-input work is bounded by the two input gradient norms and the
    output norm even when the output list extends beyond the root band. -/
theorem norm_periodicOutputDependentHighInputAnalysis_le :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset ℕ) {root cut : ℕ}, root ≤ cut →
      ∀ (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ a b c z, ‖w a b c z‖ ≤ 1) → ∀ {X Y Z : ℝ}, 0 ≤ X → 0 ≤ Y → 0 ≤ Z →
      (∀ i, ∑ a ∈ S, ((2 : ℝ) ^ a * ‖periodicDyadicUnmaskedShellCoefficients a (f 0 i)‖) ^ 2 ≤ X ^ 2) →
      (∀ j, ∑ b ∈ S, ((2 : ℝ) ^ b * ‖periodicDyadicUnmaskedShellCoefficients b (f 1 j)‖) ^ 2 ≤ Y ^ 2) →
      (∀ l c, c ∈ S → ‖periodicDyadicUnmaskedShellCoefficients c (f 2 l)‖ ≤ Z) →
      ‖periodicDyadicConvectionAnalysisSum S f
        (fun a b c z => if periodicInputCutoffAtOutput root cut c + 2 < max a b then w a b c z else 0)‖ ≤
        C * (((2 : ℝ) ^ root) ^ 2 * Real.sqrt ((2 : ℝ) ^ root)) * ((2 : ℝ) ^ cut)⁻¹ ^ 2 * X * Y * Z := by
  obtain ⟨C, hC, hbound⟩ := norm_periodicHighInputAnalysisBox_le
  refine ⟨4 * C, by positivity, ?_⟩
  intro S root cut hroot f w hw X Y Z hX hY hZ hf hg hh
  let weight (c : ℕ) := (((2 : ℝ) ^ c) ^ 2 * Real.sqrt ((2 : ℝ) ^ c)) *
    ((2 : ℝ) ^ periodicInputCutoffAtOutput root cut c)⁻¹ ^ 2
  let box (c : ℕ) := periodicHighInputAnalysisBox S {c} (periodicInputCutoffAtOutput root cut c) f w
  have hsum : ∑ c ∈ S, box c = periodicDyadicConvectionAnalysisSum S f
      (fun a b c z => if periodicInputCutoffAtOutput root cut c + 2 < max a b then w a b c z else 0) := by
    simp only [box, periodicHighInputAnalysisBox, periodicDyadicConvectionAnalysisSum,
      periodicDyadicConvectionAnalysisBox, Finset.sum_singleton]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_comm
  have hsingle (c : ℕ) (hc : c ∈ S) : ‖box c‖ ≤ weight c * (C * X * Y * Z) := by
    have h := hbound S {c} (periodicInputCutoffAtOutput root cut c) (P := (2 : ℝ) ^ c) (by positivity)
      (fun k hk => by
        rw [Finset.mem_singleton.mp hk]
        exact ⟨le_periodicInputCutoffAtOutput hroot c, le_rfl⟩)
      f w hw hX hY hZ hf hg (fun l k hk => hh l k (Finset.mem_singleton.mp hk ▸ hc))
    exact h.trans_eq (by dsimp only [weight]; ring)
  rw [← hsum]
  calc
    _ ≤ ∑ c ∈ S, ‖box c‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ S, weight c * (C * X * Y * Z) := Finset.sum_le_sum hsingle
    _ = (∑ c ∈ S, weight c) * (C * X * Y * Z) := (Finset.sum_mul _ _ _).symm
    _ ≤ (4 * ((((2 : ℝ) ^ root) ^ 2 * Real.sqrt ((2 : ℝ) ^ root)) * ((2 : ℝ) ^ cut)⁻¹ ^ 2)) *
        (C * X * Y * Z) := mul_le_mul_of_nonneg_right (sum_outputDependentHighInput_weight_le S root cut) (by positivity)
    _ = _ := by ring

end NavierStokes
