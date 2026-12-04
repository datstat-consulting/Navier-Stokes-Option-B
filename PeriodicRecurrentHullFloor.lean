import PeriodicLowFrequencyAffine
import PeriodicConvectionSynthesis

/-!
# Separation at the recurrent hull floor

The same physical cutoff controls the reset energy and separates the affine
strip from the support of the static mask. The separation is exact on the
periodic lattice, including an input exactly at the cutoff.
-/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector

/-- On a high-band mask, the exact low input is in the kernel of the
    ambient anti-Wick operator. -/
theorem periodicDyadicAmbientAntiWick_lowSynthesis_eq_zero
    (K : Finset ℤ) (D : Finset WaveVector) (M : ℝ) (hK : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (hD : ∀ n ∈ D, frequencyMagnitude n ≤ M)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (c : WaveVector → ℂ) :
    periodicDyadicAmbientAntiWick a ha ha₁ (periodicModeSynthesis D c) = 0 := by
  let E := K.biUnion periodicDyadicBandModes
  let Q := periodicDyadicAmbientAntiWick a ha ha₁
  let f := periodicModeSynthesis D c
  have hQ : Q.adjoint = Q := periodicAmbientAntiWick_adjoint_eq _ _ _ _ _ a ha ha₁
  have hQE (v : PeriodicSignalL2) : Q v = periodicModeSynthesis E (fun n => periodicModeFunctional n (Q v)) :=
    periodicAmbientAntiWick_eq_finite_synthesis _ _ _ _ _ a ha ha₁ K haK E
      (fun k hk n hn => Finset.mem_biUnion.mpr ⟨k, hk, hn⟩) v
  have hdis : Disjoint E D := Finset.disjoint_left.mpr fun n hnE hnD => by
    obtain ⟨k, hk, hn⟩ := Finset.mem_biUnion.mp hnE
    exact (not_lt_of_ge ((hD n hnD).trans (hK k hk))) (mem_periodicDyadicBandModes.mp hn).1
  change Q f = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  calc
    ⟪Q f, Q f⟫_ℂ = ⟪f, Q (Q f)⟫_ℂ := by
      simpa only [hQ] using ContinuousLinearMap.adjoint_inner_left Q (Q f) f
    _ = 0 := by
      conv_lhs => rw [hQE (Q f)]
      simp only [periodicModeSynthesis, inner_sum, inner_smul_right]
      apply Finset.sum_eq_zero
      intro n hn
      rw [← inner_conj_symm, ← mFourierCoeff_eq_inner_basis, mFourierCoeff_periodicModeSynthesis,
        if_neg (Finset.disjoint_left.mp hdis hn), map_zero, mul_zero]

set_option maxHeartbeats 900000 in
/-- Removing all input modes through the floor has no effect on the
    Leray-localized velocity, hence also no effect on its high output test. -/
theorem periodicLerayLocalizedSectionSignal_eq_remove_low_input
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (M : ℝ) (hK : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (c : WaveVector → ComplexVelocity) :
    let high (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else c n
    periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c =
      periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ high := by
  classical
  intro high
  let D := E.filter (fun n => frequencyMagnitude n ≤ M)
  let Q := periodicDyadicAmbientAntiWick a ha ha₁
  have hsum (i : Fin 3) : periodicModeSynthesis E (fun n => lerayMode n (c n) i) =
      periodicModeSynthesis D (fun n => lerayMode n (c n) i) +
        periodicModeSynthesis E (fun n => lerayMode n (high n) i) := by
    unfold periodicModeSynthesis
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : frequencyMagnitude n ≤ M <;> simp [high, hn]
  have hmask (i : Fin 3) : Q (periodicModeSynthesis E (fun n => lerayMode n (c n) i)) =
      Q (periodicModeSynthesis E (fun n => lerayMode n (high n) i)) := by
    rw [hsum, map_add]
    have hz := periodicDyadicAmbientAntiWick_lowSynthesis_eq_zero K D M hK
      (fun n hn => (Finset.mem_filter.mp hn).2) a ha ha₁ haK (fun n => lerayMode n (c n) i)
    exact (congrArg (fun x => x + Q _) hz).trans (zero_add _)
  have hmode (n : WaveVector) : periodicDyadicLerayLocalizedModes E a ha ha₁ c n =
      periodicDyadicLerayLocalizedModes E a ha ha₁ high n := by
    unfold periodicDyadicLerayLocalizedModes
    split_ifs
    · apply congrArg (lerayMode n)
      funext i
      exact congrArg (fun f : PeriodicSignalL2 => UnitAddTorus.mFourierCoeff f n) (hmask i)
    · rfl
  funext i
  apply Subtype.ext
  simp only [periodicLerayLocalizedSectionSignal, hmode]

/-- A velocity supported entirely at or below the floor is annihilated by
    the high-band localization, including its final Leray projection. -/
theorem periodicLerayLocalizedSectionSignal_eq_zero_of_below_floor
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (M : ℝ) (hK : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (c : WaveVector → ComplexVelocity)
    (hc : ∀ n, M < frequencyMagnitude n → c n = 0) :
    periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c = 0 := by
  have hhigh : (fun n => if frequencyMagnitude n ≤ M then 0 else c n) = 0 := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M
    · exact if_pos hn
    · rw [if_neg hn, hc n (lt_of_not_ge hn)]
      rfl
  rw [periodicLerayLocalizedSectionSignal_eq_remove_low_input K E hE₀ M hK a ha ha₁ haK c, hhigh]
  funext i
  apply Subtype.ext
  change periodicModeSynthesis E (fun n => periodicDyadicLerayLocalizedModes E a ha ha₁ 0 n i) = 0
  have hs : periodicModeSynthesis E (0 : WaveVector → ℂ) = 0 := by
    simp [periodicModeSynthesis]
  have hz (n : WaveVector) : periodicDyadicLerayLocalizedModes E a ha ha₁ 0 n = 0 := by
    unfold periodicDyadicLerayLocalizedModes
    simp only [Pi.zero_apply, lerayMode_zero, ← Pi.zero_def, hs, map_zero,
      ← periodicModeFunctional_apply, ite_self]
  simp [periodicModeSynthesis, hz]

/-- A dyadic mask can mix Fourier modes only when they share an active
    shell. If every such input coefficient vanishes, so does the
    localized output coefficient. -/
theorem localizedSection_coeff_eq_zero_of_no_input_on_output_shells
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (c : WaveVector → ComplexVelocity) (i : Fin 3) (n : WaveVector)
    (hc : ∀ k ∈ K, n ∈ periodicDyadicBandModes k → ∀ m ∈ periodicDyadicBandModes k, c m = 0) :
    UnitAddTorus.mFourierCoeff (periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c i : PeriodicSignalL2) n = 0 := by
  let Q := periodicDyadicAmbientAntiWick a ha ha₁
  let f (j : Fin 3) := periodicSolenoidalSectionSignal E hE₀ c j
  have hF (j : Fin 3) (m : WaveVector) (hm : c m = 0) :
      UnitAddTorus.mFourierCoeff (f j : PeriodicSignalL2) m = 0 := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => lerayMode k (c k) j)) m = 0
    simp [mFourierCoeff_periodicModeSynthesis, hm, lerayMode_zero]
  have hq (j : Fin 3) : UnitAddTorus.mFourierCoeff (Q (f j)) n = 0 := by
    rw [periodicDyadicAmbientAntiWick_eq_sum_shellSynthesis K a ha ha₁ haK (f j)]
    simp only [mFourierCoeff_eq_inner_basis, inner_sum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [← mFourierCoeff_eq_inner_basis]
    by_cases hnK : n ∈ periodicDyadicBandModes k
    · have hb : periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) (f j) = 0 := by
        unfold periodicFourierBand periodicModeSynthesis
        apply Finset.sum_eq_zero
        intro m hm
        simp [hF j m (hc k hk hnK m hm)]
      have hz : periodicDyadicMaskedShellCoefficients a ha ha₁ k (f j) = 0 := by
        simp [periodicDyadicMaskedShellCoefficients, hb]
      rw [hz, map_zero, mFourierCoeff_eq_inner_basis, inner_zero_right]
    · simp only [periodicDyadicShellSynthesis, ContinuousLinearMap.comp_apply, periodicFourierBandCLM_apply,
        mFourierCoeff_periodicFourierBand, if_neg hnK]
  change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E
    (fun k => periodicDyadicLerayLocalizedModes E a ha ha₁ c k i)) n = 0
  rw [mFourierCoeff_periodicModeSynthesis]
  by_cases hnE : n ∈ E
  · rw [if_pos hnE, periodicDyadicLerayLocalizedModes, if_pos hnE]
    change lerayMode n (fun j => UnitAddTorus.mFourierCoeff (Q (f j)) n) i = 0
    rw [show (fun j => UnitAddTorus.mFourierCoeff (Q (f j)) n) = (0 : ComplexVelocity) from funext hq, lerayMode_zero]
    rfl
  · rw [if_neg hnE]

/-- Add the new input shoulders below the old floor while keeping the
    original mask on every shell at or above it. -/
noncomputable def periodicFloorPatchedMask (M : ℝ) (a b : Phase → ℝ) : Phase → ℝ :=
  {z : Phase | M ≤ periodicDyadicScale z.1}.piecewise a b

theorem periodicFloorPatchedMask_measurable (M : ℝ) {a b : Phase → ℝ}
    (ha : Measurable a) (hb : Measurable b) : Measurable (periodicFloorPatchedMask M a b) := by
  have hscale : Measurable (fun z : Phase => periodicDyadicScale z.1) :=
    (measurable_of_countable periodicDyadicScale).comp measurable_fst
  exact ha.piecewise (measurableSet_Ici.preimage hscale) hb

theorem periodicFloorPatchedMask_abs_le_one (M : ℝ) {a b : Phase → ℝ}
    (ha : ∀ z, |a z| ≤ 1) (hb : ∀ z, |b z| ≤ 1) (z : Phase) : |periodicFloorPatchedMask M a b z| ≤ 1 := by
  by_cases hz : M ≤ periodicDyadicScale z.1
  · simpa [periodicFloorPatchedMask, Set.piecewise, hz] using ha z
  · simpa [periodicFloorPatchedMask, Set.piecewise, hz] using hb z

theorem periodicFloorPatchedMask_reflect (M : ℝ) {a b : Phase → ℝ}
    (ha : ∀ k x q, a (k, (x, -q)) = a (k, (x, q))) (hb : ∀ k x q, b (k, (x, -q)) = b (k, (x, q))) :
    ∀ k x q, periodicFloorPatchedMask M a b (k, (x, -q)) = periodicFloorPatchedMask M a b (k, (x, q)) := by
  intro k x q
  by_cases hk : M ≤ periodicDyadicScale k <;> simp [periodicFloorPatchedMask, Set.piecewise, hk, ha, hb]

/-- Only shells meeting the input and the output can affect a localized
    Fourier coefficient. -/
theorem periodicDyadicLerayLocalizedModes_eq_of_mask_agreement
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (a b : Phase → ℝ)
    (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (hbK : ∀ k ∉ K, ∀ z : PacketPoint, b (k, z) = 0)
    (c : WaveVector → ComplexVelocity) (n : WaveVector)
    (hagree : ∀ k ∈ K, n ∈ periodicDyadicBandModes k →
      (∃ m ∈ periodicDyadicBandModes k, c m ≠ 0) → ∀ z : PacketPoint, a (k, z) = b (k, z)) :
    periodicDyadicLerayLocalizedModes E a ha ha₁ c n = periodicDyadicLerayLocalizedModes E b hb hb₁ c n := by
  classical
  unfold periodicDyadicLerayLocalizedModes
  split_ifs with hn <;> try rfl
  refine congrArg (lerayMode n) (funext fun i => ?_)
  let f := periodicSolenoidalSectionSignal E hE₀ c i
  change UnitAddTorus.mFourierCoeff (periodicDyadicAmbientAntiWick a ha ha₁ f) n =
    UnitAddTorus.mFourierCoeff (periodicDyadicAmbientAntiWick b hb hb₁ f) n
  rw [periodicDyadicAmbientAntiWick_eq_sum_shellSynthesis K a ha ha₁ haK f,
    periodicDyadicAmbientAntiWick_eq_sum_shellSynthesis K b hb hb₁ hbK f]
  simp only [mFourierCoeff_eq_inner_basis, inner_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← mFourierCoeff_eq_inner_basis, ← mFourierCoeff_eq_inner_basis]
  by_cases hnk : n ∈ periodicDyadicBandModes k
  · by_cases hinput : ∃ m ∈ periodicDyadicBandModes k, c m ≠ 0
    · have hEq : periodicDyadicMaskedShellCoefficients a ha ha₁ k f =
          periodicDyadicMaskedShellCoefficients b hb hb₁ k f := by
        apply Lp.ext
        filter_upwards [coeFn_periodicDyadicMaskedShellCoefficients a ha ha₁ k f,
          coeFn_periodicDyadicMaskedShellCoefficients b hb hb₁ k f] with z hz₁ hz₂
        rw [hz₁, hz₂, hagree k hk hnk hinput z]
      rw [hEq]
    · have hzero : periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) f = 0 := by
        unfold periodicFourierBand periodicModeSynthesis
        apply Finset.sum_eq_zero
        intro m hm
        have hm₀ : c m = 0 := not_ne_iff.mp fun h => hinput ⟨m, hm, h⟩
        have hcoeff : UnitAddTorus.mFourierCoeff (f : PeriodicSignalL2) m = 0 := by
          change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun l => lerayMode l (c l) i)) m = 0
          simp [mFourierCoeff_periodicModeSynthesis, hm₀, lerayMode_zero]
        simp [hcoeff]
      simp [periodicDyadicMaskedShellCoefficients, hzero]
  · simp only [periodicDyadicShellSynthesis, ContinuousLinearMap.comp_apply, periodicFourierBandCLM_apply,
      mFourierCoeff_periodicFourierBand, if_neg hnk]

/-- Below-floor inputs only meet the new part of the patched mask. -/
theorem periodicDyadicLerayLocalizedModes_floorPatched_eq_new_of_low_input
    (K : Finset ℤ) (M : ℝ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (a b : Phase → ℝ)
    (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (hbK : ∀ k ∉ K, ∀ z : PacketPoint, b (k, z) = 0)
    (c : WaveVector → ComplexVelocity) (hc : ∀ n, M < frequencyMagnitude n → c n = 0) :
    periodicDyadicLerayLocalizedModes E (periodicFloorPatchedMask M a b)
      (periodicFloorPatchedMask_measurable M ha hb) (periodicFloorPatchedMask_abs_le_one M ha₁ hb₁) c =
      periodicDyadicLerayLocalizedModes E b hb hb₁ c := by
  funext n
  refine periodicDyadicLerayLocalizedModes_eq_of_mask_agreement K E hE₀ _ b _ _ hb hb₁ ?_ hbK c n ?_
  · intro k hk z
    by_cases h : M ≤ periodicDyadicScale k <;> simp [periodicFloorPatchedMask, Set.piecewise, h, haK k hk, hbK k hk]
  · intro k _ _ hinput z
    obtain ⟨m, hm, hne⟩ := hinput
    have hlow := (mem_periodicDyadicBandModes.mp hm).1.trans_le (le_of_not_gt (fun h => hne (hc m h)))
    simp [periodicFloorPatchedMask, Set.piecewise, hlow.not_ge]

/-- Inputs at or above four times the floor only meet the original part
    of the patched mask. -/
theorem periodicDyadicLerayLocalizedModes_floorPatched_eq_old_of_high_input
    (K : Finset ℤ) (M : ℝ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (a b : Phase → ℝ)
    (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (hbK : ∀ k ∉ K, ∀ z : PacketPoint, b (k, z) = 0)
    (c : WaveVector → ComplexVelocity) (hc : ∀ n, frequencyMagnitude n < 4 * M → c n = 0) :
    periodicDyadicLerayLocalizedModes E (periodicFloorPatchedMask M a b)
      (periodicFloorPatchedMask_measurable M ha hb) (periodicFloorPatchedMask_abs_le_one M ha₁ hb₁) c =
      periodicDyadicLerayLocalizedModes E a ha ha₁ c := by
  funext n
  refine periodicDyadicLerayLocalizedModes_eq_of_mask_agreement K E hE₀ _ a _ _ ha ha₁ ?_ haK c n ?_
  · intro k hk z
    by_cases h : M ≤ periodicDyadicScale k <;> simp [periodicFloorPatchedMask, Set.piecewise, h, haK k hk, hbK k hk]
  · intro k _ _ hinput z
    obtain ⟨m, hm, hne⟩ := hinput
    have hmLarge : 4 * M ≤ frequencyMagnitude m := le_of_not_gt fun h => hne (hc m h)
    have hk : M ≤ periodicDyadicScale k := by linarith only [hmLarge, (mem_periodicDyadicBandModes.mp hm).2]
    simp [periodicFloorPatchedMask, Set.piecewise, hk]

/-- A change to shells below the floor cannot change an output above four
    times the floor. -/
theorem periodicDyadicLerayLocalizedModes_floorPatched_eq_old_of_high_output
    (K : Finset ℤ) (M : ℝ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (a b : Phase → ℝ)
    (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (hbK : ∀ k ∉ K, ∀ z : PacketPoint, b (k, z) = 0)
    (c : WaveVector → ComplexVelocity) (n : WaveVector) (hn : 4 * M ≤ frequencyMagnitude n) :
    periodicDyadicLerayLocalizedModes E (periodicFloorPatchedMask M a b)
      (periodicFloorPatchedMask_measurable M ha hb) (periodicFloorPatchedMask_abs_le_one M ha₁ hb₁) c n =
      periodicDyadicLerayLocalizedModes E a ha ha₁ c n := by
  refine periodicDyadicLerayLocalizedModes_eq_of_mask_agreement K E hE₀ _ a _ _ ha ha₁ ?_ haK c n ?_
  · intro k hk z
    by_cases h : M ≤ periodicDyadicScale k <;> simp [periodicFloorPatchedMask, Set.piecewise, h, haK k hk, hbK k hk]
  · intro k _ hk _ z
    have h : M ≤ periodicDyadicScale k := by linarith only [hn, (mem_periodicDyadicBandModes.mp hk).2]
    simp [periodicFloorPatchedMask, Set.piecewise, h]

/-- Inputs supported through a cutoff give no localized modes at four
    times that cutoff or higher. -/
theorem localizedSection_coeff_eq_zero_above_cutoff
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (M : ℝ) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (c : WaveVector → ComplexVelocity) (hc : ∀ n, M < frequencyMagnitude n → c n = 0)
    (i : Fin 3) (n : WaveVector) (hn : 4 * M ≤ frequencyMagnitude n) :
    UnitAddTorus.mFourierCoeff (periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c i : PeriodicSignalL2) n = 0 :=
  localizedSection_coeff_eq_zero_of_no_input_on_output_shells K E hE₀ a ha ha₁ haK c i n fun k _ hkn m hkm =>
    hc m (by linarith only [hn, (mem_periodicDyadicBandModes.mp hkn).2, (mem_periodicDyadicBandModes.mp hkm).1])

/-- Inputs above four times the output cutoff cannot contribute to a
    mode at or below that cutoff after localization. -/
theorem localizedSection_coeff_eq_zero_below_input_cutoff
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (M : ℝ) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (c : WaveVector → ComplexVelocity) (hc : ∀ n, frequencyMagnitude n ≤ 4 * M → c n = 0)
    (i : Fin 3) (n : WaveVector) (hn : frequencyMagnitude n ≤ M) :
    UnitAddTorus.mFourierCoeff (periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c i : PeriodicSignalL2) n = 0 :=
  localizedSection_coeff_eq_zero_of_no_input_on_output_shells K E hE₀ a ha ha₁ haK c i n fun k _ hkn m hkm =>
    hc m (by linarith only [hn, (mem_periodicDyadicBandModes.mp hkn).1, (mem_periodicDyadicBandModes.mp hkm).2])

/-- With the localized velocity in the first input slot, a below-floor
    first input contributes zero for every packet selector. -/
theorem periodicMixedInputAnalysisSum_eq_zero_of_low_localized_input
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (M : ℝ) (hK : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (c₀ c₁ : WaveVector → ComplexVelocity) (hc₀ : ∀ n, M < frequencyMagnitude n → c₀ n = 0)
    (v : Fin 3 → PeriodicMeanZeroL2) (S : Finset ℕ)
    (w : ℕ → ℕ → ℕ → PacketPoint × PacketPoint × PacketPoint → ℂ)
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ c₀ c₁ v true) w = 0 := by
  let X := periodicMixedInputSignals E hE₀ a ha ha₁ c₀ c₁ v true
  let B (i : Fin 3) := ∑ j : Fin 3, ‖X i j‖
  have hX (j : Fin 3) : X 0 j = 0 := by
    change periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c₀ j = 0
    exact congrFun (periodicLerayLocalizedSectionSignal_eq_zero_of_below_floor K E hE₀ M hK a ha ha₁ haK c₀ hc₀) j
  have hB : B 0 = 0 := by simp [B, hX]
  obtain ⟨C, _, h⟩ := norm_periodicDyadicConvectionAnalysisSum_le_of_bounded_shells (S.sup id)
  have hb := h S X w (fun k hk => Finset.le_sup (f := id) hk) hw₁ B
    (fun i => Finset.sum_nonneg fun j _ => norm_nonneg (X i j))
    (fun i j => Finset.single_le_sum (fun l _ => norm_nonneg (X i l)) (Finset.mem_univ j))
  rw [hB, zero_mul, zero_mul, mul_zero] at hb
  exact norm_le_zero_iff.mp hb

/-- The high-band paired soft union satisfies the normalized reset bound
    for the physical velocity, with the cutoff selected before the hull. -/
theorem normalized_periodicPairedSoftUnion_reset_le {ι : Type*}
    {w : Space → Space} (hw : Continuous w) (hper : PeriodicField w)
    {M scale ε : ℝ} (hscale : 0 ≤ scale) (hreset : scale * highVelocityEnergy w M ≤ ε)
    (K : Finset ℤ) (hK : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) {A L : ℝ} (hA : 0 ≤ A)
    (hρ : ∀ k ∈ K, ∀ i ∈ H k, Measurable (ρ k i)) (j : Fin 3) :
    let a := periodicPairedSoftUnionMask K H ρ A L
    let v := periodicContinuousSignal (periodicVelocityComponent hw hper j)
    let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
    ENNReal.ofReal scale * (∫⁻ z, ENNReal.ofReal (a z) *
      ‖periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand v z‖ₑ ^ (2 : ℕ)
      ∂periodicMultiscaleMeasure) ≤ ENNReal.ofReal ε := by
  intro a v g
  have ha : Measurable a := periodicPairedSoftUnionMask_measurable K H ρ A L hρ
  have ha₁ (z : Phase) : ENNReal.ofReal (a z) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (periodicPairedSoftUnionMask_bounds K H ρ hA z).2
  have haK (k : ℤ) (hk : k ∉ K) (z : PacketPoint) : ENNReal.ofReal (a (k, z)) = 0 := by
    simp [a, periodicPairedSoftUnionMask, periodicSoftUnionMask, hk]
  have hweight (n : WaveVector) :
      (∑' k, periodicBandWeight (periodicDyadicBandModes k) (periodicDyadicBand k) n) ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn, periodicBandWeight, periodicDyadicBandModes_zero_notMem]
    · rw [tsum_periodicDyadicBandWeight_eq_one hn]
  have hband (k : ℤ) (hk : k ∈ K) (n : WaveVector) (hn : frequencyMagnitude n < M) :
      periodicBandWeight (periodicDyadicBandModes k) (periodicDyadicBand k) n = 0 := by
    have hnot : n ∉ periodicDyadicBandModes k := fun h =>
      (not_lt_of_ge ((hK k hk).trans (mem_periodicDyadicBandModes.mp h).1.le)) hn
    simp [periodicBandWeight, hnot]
  calc
    _ ≤ ENNReal.ofReal scale * ENNReal.ofReal (highVelocityEnergy w M) := mul_le_mul_right
      (lintegral_periodicMultiscaleMask_le_highVelocityEnergy hw hper j M g periodicDyadicBandModes periodicDyadicBand
        (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)) hweight
        (ENNReal.measurable_ofReal.comp ha) ha₁ K haK hband) _
    _ = ENNReal.ofReal (scale * highVelocityEnergy w M) := (ENNReal.ofReal_mul hscale).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreset

end NavierStokes
