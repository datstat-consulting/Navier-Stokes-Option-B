import PeriodicLowFirstConvection

/-!
# Residual terms at the recurrent frequency floor

The floor source has two terms with a high residual. The interaction of
two low inputs is confined to the shells that meet the floor. The high
residual terms use the measured deficit in the corresponding input slot.
-/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

private theorem periodicSolenoidalSectionSignal_floor_split (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (M : ℝ) (d : WaveVector → ComplexVelocity) :
    periodicSolenoidalSectionSignal E hE₀ d =
      periodicSolenoidalSectionSignal E hE₀ (fun n => if frequencyMagnitude n ≤ M then d n else 0) +
        periodicSolenoidalSectionSignal E hE₀ (fun n => if frequencyMagnitude n ≤ M then 0 else d n) := by
  funext i
  apply Subtype.ext
  change periodicModeSynthesis E (fun n => lerayMode n (d n) i) =
    periodicModeSynthesis E (fun n => lerayMode n (if frequencyMagnitude n ≤ M then d n else 0) i) +
      periodicModeSynthesis E (fun n => lerayMode n (if frequencyMagnitude n ≤ M then 0 else d n) i)
  unfold periodicModeSynthesis
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : frequencyMagnitude n ≤ M <;> simp [hn, lerayMode_zero]

/-- The exact floor source separates the two-low work from the two terms
    involving the high residual of the projected velocity. -/
theorem SolvesOn.floorMixedRegistrySourceTest_pairing_split_highResidual {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (K : Finset ℤ) (M : ℝ) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let D := retainedRegistryInputModes N E
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
    let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
    let g := periodicSolenoidalSectionSignal E hE₀ lo
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    let r := periodicSolenoidalSectionSignal E hE₀ hi - v
    ⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ false w c,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S ![g, v, v] w +
      periodicDyadicConvectionAnalysisSum S ![g, g, v] w +
      periodicDyadicConvectionAnalysisSum S ![g, r, v] w +
      periodicDyadicConvectionAnalysisSum S ![r, g, v] w := by
  intro c D d lo hi g v r
  let f := periodicSolenoidalSectionSignal E hE₀ d
  have hv := periodicLerayLocalizedSectionSignal_eq_remove_low_input K E hE₀ M hKM a ha ha₁ haK d
  change v = periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ hi at hv
  have hX : periodicMixedInputSignals E hE₀ a ha ha₁ hi lo v false = ![r, g, v] := by
    simp [periodicMixedInputSignals, r, g, ← hv]
  have hf : f = g + periodicSolenoidalSectionSignal E hE₀ hi := periodicSolenoidalSectionSignal_floor_split E hE₀ M d
  have hres : f - v = g + r := by rw [hf]; dsimp only [r]; abel
  have hPair := hu.floorMixedRegistrySourceTest_pairing_split_low_transport ht K M hKM S N E hE₀ a ha ha₁ haK w hw hw₁
  change _ = periodicDyadicConvectionAnalysisSum S ![g, v, v] w +
    periodicDyadicConvectionAnalysisSum S ![g, f - v, v] w +
    periodicDyadicConvectionAnalysisSum S (periodicMixedInputSignals E hE₀ a ha ha₁ hi lo v false) w at hPair
  rw [hPair, hX, hres, periodicDyadicConvectionAnalysisSum_add_second S g g r v w hw hw₁]
  abel

set_option maxHeartbeats 1050000 in
/-- The output shell of a selected interaction of two below-floor inputs
    has lower scale less than four times the floor. -/
theorem periodicDyadicConvectionAnalysisSum_low_inputs_eq_near_floor
    (S : Finset ℕ) (M : ℝ) (f g v : Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n = 0)
    (hg : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    periodicDyadicConvectionAnalysisSum S ![f, g, v] w =
      periodicDyadicConvectionAnalysisBox S S (S.filter fun c => (2 : ℝ) ^ c < 4 * M) ![f, g, v] w := by
  obtain ⟨C, _, hslice⟩ := norm_periodicDyadicSelectedConvectionForm_le_second_scale
  have hs (u : Fin 3 → PeriodicMeanZeroL2)
      (hu : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (u i : PeriodicSignalL2) n = 0)
      (a : ℕ) (ha : M ≤ (2 : ℝ) ^ a) (i : Fin 3) :
      periodicDyadicUnmaskedShellCoefficients (a : ℤ) (u i) = 0 := by
    have hM : M ≤ periodicDyadicScale (a : ℤ) := by simpa only [periodicDyadicScale, zpow_natCast] using ha
    apply unmaskedShell_eq_zero_of_modes
    intro n hn
    exact hu i n (hM.trans_lt (mem_periodicDyadicBandModes.mp hn).1)
  unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro c hc hcn
  let k : Fin 3 → ℤ := ![↑a, ↑b, ↑c]
  let e : Fin 3 → ComplexVelocity := ![Pi.single i 1, Pi.single j 1, Pi.single l 1]
  let F : Fin 3 → PeriodicPhaseL2 := ![periodicDyadicUnmaskedShellCoefficients (a : ℤ) (f i),
    periodicDyadicUnmaskedShellCoefficients (b : ℤ) (g j), periodicDyadicUnmaskedShellCoefficients (c : ℤ) (v l)]
  change periodicDyadicSelectedConvectionForm k e F (w a b c) = 0
  have hk (s : Fin 3) : 0 ≤ k s := by fin_cases s <;> exact Int.natCast_nonneg _
  have hterm := hslice k hk e F (w a b c) (hw a b c)
  by_cases ha : M ≤ (2 : ℝ) ^ a
  · apply norm_le_zero_iff.mp
    have hzero : F 0 = 0 := hs f hf a ha i
    simpa only [hzero, norm_zero, zero_mul, mul_zero] using hterm
  by_cases hb : M ≤ (2 : ℝ) ^ b
  · apply norm_le_zero_iff.mp
    have hzero : F 1 = 0 := hs g hg b hb j
    simpa only [hzero, norm_zero, zero_mul, mul_zero] using hterm
  have h4 : 4 * M ≤ (2 : ℝ) ^ c := le_of_not_gt fun h => hcn (Finset.mem_filter.mpr ⟨hc, h⟩)
  have hab : (2 : ℝ) ^ max a b < M := by
    rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact lt_of_not_ge ha
    · exact lt_of_not_ge hb
  have hgap : max a b + 3 ≤ c := by
    by_contra! hh
    have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (show c ≤ max a b + 2 by omega)
    rw [pow_add] at h
    norm_num at h
    linarith only [h4, h, hab]
  have hgap' : max (a : ℤ) (b : ℤ) + 3 ≤ (c : ℤ) := by omega
  unfold periodicDyadicSelectedConvectionForm
  apply integral_eq_zero_of_ae
  filter_upwards with z
  change w a b c z * (periodicDyadicConvectionKernel (a : ℤ) (b : ℤ) (c : ℤ)
    z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2) * _) = 0
  rw [periodicDyadicConvectionKernel_eq_zero_of_scale_gap (Or.inr (Or.inr hgap')), zero_mul, mul_zero]

theorem periodicDyadicConvectionAnalysisSum_two_low_eq_near_floor
    (S : Finset ℕ) (M : ℝ) (g v : Fin 3 → PeriodicMeanZeroL2)
    (hg : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    periodicDyadicConvectionAnalysisSum S ![g, g, v] w =
      periodicDyadicConvectionAnalysisBox S S (S.filter fun c => (2 : ℝ) ^ c < 4 * M) ![g, g, v] w :=
  periodicDyadicConvectionAnalysisSum_low_inputs_eq_near_floor S M g g v hg hg w hw

/-- A selector confined to sufficiently high outputs rejects any pair of
    inputs supported through the same low cutoff. -/
theorem periodicDyadicConvectionAnalysisSum_low_inputs_eq_zero_of_far_output
    (S : Finset ℕ) (M : ℝ) (f g v : Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n = 0)
    (hg : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c z, ‖w a b c z‖ ≤ 1)
    (hfar : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (2 : ℝ) ^ c < 4 * M → ∀ z, w a b c z = 0) :
    periodicDyadicConvectionAnalysisSum S ![f, g, v] w = 0 := by
  rw [periodicDyadicConvectionAnalysisSum_low_inputs_eq_near_floor S M f g v hf hg w hw]
  unfold periodicDyadicConvectionAnalysisBox
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ =>
    Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
  obtain ⟨hcS, hcM⟩ := Finset.mem_filter.mp hc
  simp [periodicDyadicSelectedConvectionForm, hfar a ha b hb c hcS hcM]

set_option maxHeartbeats 1150000 in
/-- A near-floor output and an input through the floor cannot interact
    with an input whose modes all lie above the enlarged output strip.
    The statement applies in either input slot. -/
theorem periodicDyadicConvectionAnalysisSum_near_output_eq_zero_of_high_input
    (S : Finset ℕ) (M : ℝ) (hM : 0 ≤ M) (f g v : Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n = 0)
    (hg : ∀ i n, frequencyMagnitude n ≤ 1024 * M → UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0)
    (second : Bool) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c z, ‖w a b c z‖ ≤ 1)
    (hnear : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, 64 * M ≤ (2 : ℝ) ^ c → ∀ z, w a b c z = 0) :
    periodicDyadicConvectionAnalysisSum S (if second then ![f, g, v] else ![g, f, v]) w = 0 := by
  let u := if second then ![f, g, v] else ![g, f, v]
  change periodicDyadicConvectionAnalysisSum S u w = 0
  unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ =>
    Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun c hc => ?_
  by_cases hout : 64 * M ≤ (2 : ℝ) ^ c
  · simp [periodicDyadicSelectedConvectionForm, hnear a ha b hb c hc hout]
  let k : Fin 3 → ℤ := ![↑a, ↑b, ↑c]
  let e : Fin 3 → ComplexVelocity := ![Pi.single i 1, Pi.single j 1, Pi.single l 1]
  let F : Fin 3 → PeriodicPhaseL2 := ![periodicDyadicUnmaskedShellCoefficients (a : ℤ) (u 0 i),
    periodicDyadicUnmaskedShellCoefficients (b : ℤ) (u 1 j), periodicDyadicUnmaskedShellCoefficients (c : ℤ) (u 2 l)]
  change periodicDyadicSelectedConvectionForm k e F (w a b c) = 0
  let low := if second then a else b
  let high := if second then b else a
  have hlowShell (m : ℕ) (hm : M ≤ (2 : ℝ) ^ m) (p : Fin 3) :
      periodicDyadicUnmaskedShellCoefficients (m : ℤ) (f p) = 0 := by
    apply unmaskedShell_eq_zero_of_modes
    intro n hn
    exact hf p n ((by simpa only [periodicDyadicScale, zpow_natCast] using hm :
      M ≤ periodicDyadicScale (m : ℤ)).trans_lt (mem_periodicDyadicBandModes.mp hn).1)
  have hhighShell (m : ℕ) (hm : (2 : ℝ) ^ m < 256 * M) (p : Fin 3) :
      periodicDyadicUnmaskedShellCoefficients (m : ℤ) (g p) = 0 := by
    apply unmaskedShell_eq_zero_of_modes
    intro n hn
    have h := (mem_periodicDyadicBandModes.mp hn).2
    rw [periodicDyadicScale, zpow_natCast] at h
    exact hg p n (by linarith only [h, hm])
  obtain ⟨C, _, hslice⟩ := norm_periodicDyadicSelectedConvectionForm_le_second_scale
  have hk (p : Fin 3) : 0 ≤ k p := by fin_cases p <;> exact Int.natCast_nonneg _
  have hterm := hslice k hk e F (w a b c) (hw a b c)
  by_cases hlow : M ≤ (2 : ℝ) ^ low
  · apply norm_le_zero_iff.mp
    cases second
    · have hz : F 1 = 0 := hlowShell b hlow j
      simpa only [hz, norm_zero, zero_mul, mul_zero] using hterm
    · have hz : F 0 = 0 := hlowShell a hlow i
      simpa only [hz, norm_zero, zero_mul, mul_zero] using hterm
  by_cases hhigh : (2 : ℝ) ^ high < 256 * M
  · apply norm_le_zero_iff.mp
    cases second
    · have hz : F 0 = 0 := hhighShell a hhigh i
      simpa only [hz, norm_zero, zero_mul, mul_zero] using hterm
    · have hz : F 1 = 0 := hhighShell b hhigh j
      simpa only [hz, norm_zero, zero_mul, mul_zero] using hterm
  have hsmall : (2 : ℝ) ^ max low c < 64 * M := by
    rcases max_cases low c with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact (lt_of_not_ge hlow).trans_le (by linarith only [hM])
    · exact lt_of_not_ge hout
  have hgap : max low c + 3 ≤ high := by
    by_contra! hh
    have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (show high ≤ max low c + 2 by omega)
    rw [pow_add] at h
    norm_num at h
    linarith only [le_of_not_gt hhigh, h, hsmall]
  have hgap' : max (b : ℤ) (c : ℤ) + 3 ≤ (a : ℤ) ∨ max (a : ℤ) (c : ℤ) + 3 ≤ (b : ℤ) := by
    cases second
    · left
      change max b c + 3 ≤ a at hgap
      exact_mod_cast hgap
    · right
      change max a c + 3 ≤ b at hgap
      exact_mod_cast hgap
  unfold periodicDyadicSelectedConvectionForm
  apply integral_eq_zero_of_ae
  filter_upwards with z
  change w a b c z * (periodicDyadicConvectionKernel (a : ℤ) (b : ℤ) (c : ℤ)
    z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2) * _) = 0
  rw [periodicDyadicConvectionKernel_eq_zero_of_scale_gap
    (hgap'.elim Or.inl (fun h => Or.inr (Or.inl h))), zero_mul, mul_zero]

set_option maxHeartbeats 700000 in
/-- The selected work of two below-floor inputs depends only on the output
    Fourier coefficients up through sixteen times the floor. -/
theorem periodicDyadicConvectionAnalysisSum_low_inputs_eq_of_output_agreement
    (S : Finset ℕ) (M : ℝ) (f g v v' : Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n = 0)
    (hg : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0)
    (hv : ∀ i n, frequencyMagnitude n ≤ 16 * M →
      UnitAddTorus.mFourierCoeff (v i : PeriodicSignalL2) n = UnitAddTorus.mFourierCoeff (v' i : PeriodicSignalL2) n)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    periodicDyadicConvectionAnalysisSum S ![f, g, v] w = periodicDyadicConvectionAnalysisSum S ![f, g, v'] w := by
  rw [periodicDyadicConvectionAnalysisSum_low_inputs_eq_near_floor S M f g v hf hg w hw,
    periodicDyadicConvectionAnalysisSum_low_inputs_eq_near_floor S M f g v' hf hg w hw]
  have hcoef (k : ℕ) (hk : (2 : ℝ) ^ k < 4 * M) (i : Fin 3) :
      periodicDyadicUnmaskedShellCoefficients (k : ℤ) (v i) = periodicDyadicUnmaskedShellCoefficients (k : ℤ) (v' i) := by
    simp only [periodicDyadicUnmaskedShellCoefficients_eq_sum_analyzedModes]
    apply Finset.sum_congr rfl
    intro n hn
    have hscale : periodicDyadicScale (k : ℤ) < 4 * M := by simpa only [periodicDyadicScale, zpow_natCast] using hk
    have hfreq := (mem_periodicDyadicBandModes.mp hn).2
    rw [hv i n (by linarith only [hscale, hfreq])]
  unfold periodicDyadicConvectionAnalysisBox
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c hc => ?_
  have h := hcoef c (Finset.mem_filter.mp hc).2 l
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using
    congrArg (fun C => periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)]
      ![Pi.single i (1 : ℂ), Pi.single j 1, Pi.single l 1]
      ![periodicDyadicUnmaskedShellCoefficients (a : ℤ) (f i),
        periodicDyadicUnmaskedShellCoefficients (b : ℤ) (g j), C] (w a b c)) h

theorem periodicDyadicConvectionAnalysisSum_two_low_eq_of_output_agreement
    (S : Finset ℕ) (M : ℝ) (g v v' : Fin 3 → PeriodicMeanZeroL2)
    (hg : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0)
    (hv : ∀ i n, frequencyMagnitude n ≤ 16 * M →
      UnitAddTorus.mFourierCoeff (v i : PeriodicSignalL2) n = UnitAddTorus.mFourierCoeff (v' i : PeriodicSignalL2) n)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    periodicDyadicConvectionAnalysisSum S ![g, g, v] w = periodicDyadicConvectionAnalysisSum S ![g, g, v'] w :=
  periodicDyadicConvectionAnalysisSum_low_inputs_eq_of_output_agreement S M g g v v' hg hg hv w hw

set_option maxHeartbeats 650000 in
/-- For a hull supported above the floor, the two-low term sees only the
    localized output strip from the floor to sixteen times the floor. -/
theorem periodicDyadicConvectionAnalysisSum_low_inputs_eq_localized_floor_strip
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (M : ℝ) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (d : WaveVector → ComplexVelocity)
    (S : Finset ℕ) (f g : Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (f i : PeriodicSignalL2) n = 0)
    (hg : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    let D := E.filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 16 * M)
    let hD₀ : (0 : WaveVector) ∉ D := fun h => hE₀ ((Finset.mem_filter.mp h).1)
    let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    let vStrip := periodicSolenoidalSectionSignal D hD₀ m
    periodicDyadicConvectionAnalysisSum S ![f, g, v] w = periodicDyadicConvectionAnalysisSum S ![f, g, vStrip] w := by
  intro D hD₀ m v vStrip
  apply periodicDyadicConvectionAnalysisSum_low_inputs_eq_of_output_agreement S M f g v vStrip hf hg _ w hw
  intro i n hn
  have hm (k : WaveVector) : lerayMode k (m k) = m k := by
    apply lerayMode_of_solenoidal
    change waveDot k (periodicDyadicLerayLocalizedModes E a ha ha₁ d k) = 0
    unfold periodicDyadicLerayLocalizedModes
    split_ifs <;> simp
  have hStrip : UnitAddTorus.mFourierCoeff (vStrip i : PeriodicSignalL2) n = if n ∈ D then m n i else 0 := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis D (fun k => lerayMode k (m k) i)) n = _
    simp only [hm, mFourierCoeff_periodicModeSynthesis]
  by_cases hM : frequencyMagnitude n ≤ M
  · have hnD : n ∉ D := fun h => (not_lt_of_ge hM) (Finset.mem_filter.mp h).2.1
    rw [hStrip, if_neg hnD]
    exact localizedSection_coeff_eq_zero_below_floor K E hE₀ M hKM a ha ha₁ haK d i n hM
  · have hnD : n ∈ D ↔ n ∈ E := by simp only [D, Finset.mem_filter, lt_of_not_ge hM, hn, and_true]
    simp only [hStrip, hnD]
    exact mFourierCoeff_periodicModeSynthesis _ _ _

theorem periodicDyadicConvectionAnalysisSum_two_low_eq_localized_floor_strip
    (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (M : ℝ) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (d : WaveVector → ComplexVelocity)
    (S : Finset ℕ) (g : Fin 3 → PeriodicMeanZeroL2)
    (hg : ∀ i n, M < frequencyMagnitude n → UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ a b c z, ‖w a b c z‖ ≤ 1) :
    let D := E.filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 16 * M)
    let hD₀ : (0 : WaveVector) ∉ D := fun h => hE₀ ((Finset.mem_filter.mp h).1)
    let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    let vStrip := periodicSolenoidalSectionSignal D hD₀ m
    periodicDyadicConvectionAnalysisSum S ![g, g, v] w = periodicDyadicConvectionAnalysisSum S ![g, g, vStrip] w :=
  periodicDyadicConvectionAnalysisSum_low_inputs_eq_localized_floor_strip K E hE₀ M hKM a ha ha₁ haK d S g g hg hg w hw

set_option maxHeartbeats 1200000 in
/-- Both high-residual terms are bounded by the measured core deficit.
    The selectors may restrict different slots and the bound is uniform
    in the Fourier section and in the retained shell list. -/
theorem SolvesOn.exists_recurrentFloor_highResidual_bound {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (K : Finset ℤ) (M : ℝ), 0 ≤ M → (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
        (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1), (∀ z, 0 ≤ a z) →
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      ∀ (core : Set Phase), MeasurableSet core →
      ∀ (w₁ w₀ : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ a b c z, ‖w₁ a b c z‖ ≤ 1) → (∀ a b c z, ‖w₀ a b c z‖ ≤ 1) →
      (∀ a b c z, w₁ a b c z ≠ 0 → ((b : ℤ), z.2.1) ∈ core) →
      (∀ a b c z, w₀ a b c z ≠ 0 → ((a : ℤ), z.1) ∈ core) →
      ∀ R : ℝ, 0 ≤ R →
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then c n else 0
      let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
      let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
      let f := periodicSolenoidalSectionSignal E hE₀ d
      let g := periodicSolenoidalSectionSignal E hE₀ lo
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      let r := periodicSolenoidalSectionSignal E hE₀ hi - v
      let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let V := Real.sqrt (∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re)
      let G := Real.sqrt (∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m n i‖) ^ 2)
      (∀ i, periodicDyadicCoefficientPower 0 core (periodicDyadicGaussianIsometry (r i)) ≤ ENNReal.ofReal (R ^ 2)) →
      ‖periodicDyadicConvectionAnalysisSum S ![g, r, v] w₁‖ + ‖periodicDyadicConvectionAnalysisSum S ![r, g, v] w₀‖ ≤
        C * Real.sqrt (cellEnergy 0 u₀) * R * ((M * Real.sqrt M) * G + (M ^ 2 * Real.sqrt M) * V) := by
  obtain ⟨C₁, hC₁, hfirst⟩ := norm_periodicDyadicConvectionAnalysisSum_low_first_regional
  obtain ⟨C₀, hC₀, hsecond⟩ := norm_periodicDyadicConvectionAnalysisSum_low_second_regional
  refine ⟨max C₁ C₀, hC₁.trans (le_max_left _ _), ?_⟩
  intro t ht K M hM hKM S N E hE₀ a ha ha₁ ha₀ haK core hcore w₁ w₀ hw₁ hw₀ hs₁ hs₀ R hR
    c D d lo hi f g v r m Q V G hr
  let B := Real.sqrt (cellEnergy 0 u₀)
  let L := D.filter (fun n => frequencyMagnitude n ≤ M)
  have hlo : lo = fun n => if n ∈ L then c n else 0 := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M <;> simp [lo, d, L, hn]
  have hg (i : Fin 3) : ‖g i‖ ≤ B := by
    dsimp only [g]
    rw [hlo]
    exact hu.norm_cutSolenoidalSection_le_initial hν ht L E hE₀
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) i
  have hgs (i : Fin 3) (n : WaveVector) (hn : M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0 := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => lerayMode k (lo k) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, lo, hn.not_ge]
  have hvs := localizedSection_coeff_eq_zero_below_floor K E hE₀ M hKM a ha ha₁ haK d
  have hrs (i : Fin 3) (n : WaveVector) (hn : frequencyMagnitude n ≤ M) :
      UnitAddTorus.mFourierCoeff (r i : PeriodicSignalL2) n = 0 := by
    change periodicModeFunctional n (periodicModeSynthesis E (fun k => lerayMode k (hi k) i) - (v i : PeriodicSignalL2)) = 0
    rw [map_sub, periodicModeFunctional_apply, periodicModeFunctional_apply, hvs i n hn]
    simp [mFourierCoeff_periodicModeSynthesis, hi, hn]
  have hv (i : Fin 3) : ‖v i‖ ≤ V := by
    rw [← Real.sqrt_sq (norm_nonneg (v i))]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)).trans
      (sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic E hE₀ a ha ha₁ ha₀ d))
  have hpow {s : PeriodicMeanZeroL2} {X : ℝ} (hx : ‖s‖ ≤ X) :
      periodicDyadicCoefficientPower 0 univ (periodicDyadicGaussianIsometry s) ≤ ENNReal.ofReal (X ^ 2) := by
    rw [periodicDyadicCoefficientPower_zero_univ]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  let U₁ : Fin 3 → Set Phase := ![univ, core, univ]
  let U₀ : Fin 3 → Set Phase := ![core, univ, univ]
  have hU₁ (i : Fin 3) : MeasurableSet (U₁ i) := by fin_cases i <;> first | exact MeasurableSet.univ | exact hcore
  have hU₀ (i : Fin 3) : MeasurableSet (U₀ i) := by fin_cases i <;> first | exact MeasurableSet.univ | exact hcore
  have hvG (i : Fin 3) : Real.sqrt (∑ k ∈ S, ((2 : ℝ) ^ k *
      ‖periodicDyadicRegionalShellCoefficients (U₁ 2) (hU₁ 2) (k : ℤ) (v i)‖) ^ 2) ≤ G := by
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)).trans
      (sqrt_sum_localized_shellGradient_le S E hE₀ a ha ha₁ d i)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (norm_periodicDyadicRestrictCoefficients_le _ _ _) (by positivity)
  have h₁ := hfirst S hM g r v hgs U₁ hU₁ w₁ hw₁
    (fun k l m z hz => ⟨mem_univ _, hs₁ k l m z hz, mem_univ _⟩) B R G
    (Real.sqrt_nonneg _) hR (Real.sqrt_nonneg _) (fun i => hpow (hg i)) hr hvG
  let A : Fin 3 → ℝ := ![R, B, V]
  have hA (i : Fin 3) : 0 ≤ A i := by fin_cases i <;> first | exact hR | exact Real.sqrt_nonneg _
  have hA' (i j : Fin 3) : periodicDyadicCoefficientPower 0 (U₀ i)
      (periodicDyadicGaussianIsometry (![r, g, v] i j)) ≤ ENNReal.ofReal (A i ^ 2) := by
    fin_cases i
    · exact hr j
    · exact hpow (hg j)
    · exact hpow (hv j)
  have h₀ := hsecond S hM r g v hrs hgs hvs U₀ hU₀ w₀ hw₀
    (fun k l m z hz => ⟨hs₀ k l m z hz, mem_univ _, mem_univ _⟩) A hA hA'
  change ‖periodicDyadicConvectionAnalysisSum S ![r, g, v] w₀‖ ≤ C₀ * (M ^ 2 * Real.sqrt M) * R * B * V at h₀
  calc
    _ ≤ C₁ * (M * Real.sqrt M) * B * R * G + C₀ * (M ^ 2 * Real.sqrt M) * R * B * V := add_le_add h₁ h₀
    _ = C₁ * (B * R * ((M * Real.sqrt M) * G)) + C₀ * (B * R * ((M ^ 2 * Real.sqrt M) * V)) := by ring
    _ ≤ max C₁ C₀ * (B * R * ((M * Real.sqrt M) * G)) + max C₁ C₀ * (B * R * ((M ^ 2 * Real.sqrt M) * V)) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by dsimp only [B, G]; positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by dsimp only [B, V]; positivity))
    _ = _ := by dsimp only [B]; ring

set_option maxHeartbeats 990000 in
/-- The core coefficient budget of the high residual comes from the
    mask deficit and the regular tail of the reanalysis kernel. The shell
    cover can include zero mask bands. -/
theorem SolvesOn.exists_recurrentFloor_highResidual_core_power {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (order : ℕ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t ∈ Ico 0 T,
      ∀ (K cover : Finset ℤ), K ⊆ cover → ∀ (M : ℝ), (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      ∀ (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ cover, periodicDyadicBandModes k ⊆ E) →
      (∀ n ∈ retainedRegistryInputModes N E, M < frequencyMagnitude n →
        ∀ k, n ∈ periodicDyadicBandModes k → k ∈ cover) →
      ∀ (core : Set Phase), MeasurableSet core → ∀ {L δ : ℝ}, 0 < L → 0 ≤ δ →
      ∀ (a : Phase → ℝ) (ha : Measurable a), (∀ z, 0 ≤ a z) → ∀ ha₁ : ∀ z, |a z| ≤ 1,
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      (∀ z ∈ core, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ cover → 1 - a w ≤ δ) →
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then c n else 0
      let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      let r := periodicSolenoidalSectionSignal E hE₀ hi - v
      ∀ i, periodicDyadicCoefficientPower 0 core (periodicDyadicGaussianIsometry (r i)) ≤
        ENNReal.ofReal ((3 * (C₀ * δ + C / L ^ order) * Real.sqrt (cellEnergy 0 u₀)) ^ 2) := by
  obtain ⟨C₀, hC₀, C, hC, hreg⟩ := periodicDyadicCoefficientPower_lerayLocalized_regions_le order
  refine ⟨C₀, hC₀, C, hC, ?_⟩
  intro t ht K cover hKcover M hKM N E hE₀ hE hcover core hcore L δ hL hδ a ha ha₀ ha₁ haK hnear c D d hi v r i
  let Dₕ := D.filter (fun n => M < frequencyMagnitude n)
  let fₕ := periodicSolenoidalSectionSignal E hE₀ hi
  let A := C₀ * δ + C / L ^ order
  let B := Real.sqrt (cellEnergy 0 u₀)
  have hA : 0 ≤ A := add_nonneg (mul_nonneg hC₀ hδ) (div_nonneg hC (pow_nonneg hL.le _))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hhi : hi = fun n => if n ∈ Dₕ then c n else 0 := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M <;> simp [hi, d, Dₕ, hn, lt_of_not_ge]
  have hDₕE : Dₕ ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hactive (n : WaveVector) (hn : n ∈ Dₕ) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ cover :=
    hcover n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2 k hk
  have hcoverK (k : ℤ) (hk : k ∉ cover) (z : PacketPoint) : a (k, z) = 0 :=
    haK k (fun h => hk (hKcover h)) z
  have hsol (n : WaveVector) : waveDot n (hi n) = 0 := by
    by_cases hn : n ∈ Dₕ
    · simp only [hhi, if_pos hn]
      exact velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice ht) n
    · simp [hhi, hn, waveDot]
  have hv := periodicLerayLocalizedSectionSignal_eq_remove_low_input K E hE₀ M hKM a ha ha₁ haK d
  change v = periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ hi at hv
  have hBudget (j : Fin 3) : ‖fₕ j‖ ≤ B := by
    dsimp only [fₕ]
    rw [hhi]
    exact hu.norm_cutSolenoidalSection_le_initial hν ht Dₕ E hE₀ hDₕE j
  have hinput : (∑ j : Fin 3, periodicDyadicCoefficientPower 0 univ (periodicDyadicGaussianIsometry (fₕ j))) ≤
      ENNReal.ofReal (3 * B ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
    calc
      _ ≤ ∑ _ : Fin 3, ENNReal.ofReal (B ^ 2) := Finset.sum_le_sum fun j _ => by
        rw [periodicDyadicCoefficientPower_zero_univ]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hBudget j) 2)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have h := (hreg 0 cover E Dₕ hE₀ hDₕE hE hactive core ∅ hcore MeasurableSet.empty
    hL hδ (zero_le_one : (0 : ℝ) ≤ 1) a ha ha₀ ha₁ hcoverK hnear (fun _ hz => False.elim hz)
    hi (fun n hn => by simp only [hhi, if_neg hn]) hsol i).1
  change periodicDyadicCoefficientPower 0 core (periodicDyadicGaussianIsometry
    (fₕ i - periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ hi i)) ≤ _ at h
  rw [← hv] at h
  change periodicDyadicCoefficientPower 0 core (periodicDyadicGaussianIsometry (r i)) ≤ _ at h
  simp only [pow_zero, one_mul] at h
  refine h.trans ((mul_le_mul_right hinput _).trans_eq ?_)
  change 3 * ENNReal.ofReal A ^ 2 * ENNReal.ofReal (3 * B ^ 2) = ENNReal.ofReal ((3 * A * B) ^ 2)
  rw [← ENNReal.ofReal_pow hA, ← (show ENNReal.ofReal (3 : ℝ) = 3 by norm_num),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg A))]
  congr 1
  ring

/-- Restriction and its complement partition the full signed analysis sum. -/
theorem periodicDyadicConvectionAnalysisSum_eq_region_add_compl (S : Finset ℕ)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ a b c, Measurable (w a b c)) (hw₁ : ∀ a b c z, ‖w a b c z‖ ≤ 1)
    (U : ℕ → ℕ → ℕ → Set PacketTriple) (hU : ∀ a b c, MeasurableSet (U a b c)) :
    periodicDyadicConvectionAnalysisSum S f w =
      periodicDyadicConvectionAnalysisSum S f (fun a b c => (U a b c).indicator (w a b c)) +
      periodicDyadicConvectionAnalysisSum S f (fun a b c => (U a b c)ᶜ.indicator (w a b c)) := by
  unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  exact periodicDyadicSelectedConvectionForm_eq_region_add_compl _ _ _ _ (hw a b c) (hw₁ a b c) _ (hU a b c)

/-- The physical floor pairing records the core and complementary parts
    of each high residual separately and keeps the two-low work near the floor. -/
theorem SolvesOn.floorMixedRegistrySourceTest_pairing_split_residual_core {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (K : Finset ℤ) (M : ℝ) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (core : Set Phase) (hcore : MeasurableSet core)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let D := retainedRegistryInputModes N E
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
    let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
    let g := periodicSolenoidalSectionSignal E hE₀ lo
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    let r := periodicSolenoidalSectionSignal E hE₀ hi - v
    let U₁ (_ l _ : ℕ) : Set PacketTriple := {z | ((l : ℤ), z.2.1) ∈ core}
    let U₀ (k _ _ : ℕ) : Set PacketTriple := {z | ((k : ℤ), z.1) ∈ core}
    ⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ false w c,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S ![g, v, v] w +
      periodicDyadicConvectionAnalysisSum S ![g, r, v] (fun k l m => (U₁ k l m).indicator (w k l m)) +
      periodicDyadicConvectionAnalysisSum S ![r, g, v] (fun k l m => (U₀ k l m).indicator (w k l m)) +
      periodicDyadicConvectionAnalysisBox S S (S.filter fun k => (2 : ℝ) ^ k < 4 * M) ![g, g, v] w +
      periodicDyadicConvectionAnalysisSum S ![g, r, v] (fun k l m => (U₁ k l m)ᶜ.indicator (w k l m)) +
      periodicDyadicConvectionAnalysisSum S ![r, g, v] (fun k l m => (U₀ k l m)ᶜ.indicator (w k l m)) := by
  intro c D d lo hi g v r U₁ U₀
  have hU₁ (k l m : ℕ) : MeasurableSet (U₁ k l m) :=
    hcore.preimage (measurable_const.prodMk (measurable_fst.comp measurable_snd))
  have hU₀ (k l m : ℕ) : MeasurableSet (U₀ k l m) := hcore.preimage (measurable_const.prodMk measurable_fst)
  have hgs (i : Fin 3) (n : WaveVector) (hn : M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0 := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => lerayMode k (lo k) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, lo, hn.not_ge]
  have hPair := hu.floorMixedRegistrySourceTest_pairing_split_highResidual ht K M hKM S N E hE₀ a ha ha₁ haK w hw hw₁
  change _ = periodicDyadicConvectionAnalysisSum S ![g, v, v] w + periodicDyadicConvectionAnalysisSum S ![g, g, v] w +
    periodicDyadicConvectionAnalysisSum S ![g, r, v] w + periodicDyadicConvectionAnalysisSum S ![r, g, v] w at hPair
  rw [hPair, periodicDyadicConvectionAnalysisSum_two_low_eq_near_floor S M g v hgs w hw₁,
    periodicDyadicConvectionAnalysisSum_eq_region_add_compl S ![g, r, v] w hw hw₁ U₁ hU₁,
    periodicDyadicConvectionAnalysisSum_eq_region_add_compl S ![r, g, v] w hw hw₁ U₀ hU₀]
  abel

set_option maxHeartbeats 1000000 in
/-- The sum of the two core terms in the exact floor decomposition
    gains the mask deficit and the phase-distance tail. -/
theorem SolvesOn.exists_recurrentFloor_highResidual_core_bound {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (order : ℕ) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ t ∈ Ico 0 T,
      ∀ (K cover : Finset ℤ), K ⊆ cover → ∀ (M : ℝ), 0 ≤ M → (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ k ∈ cover, periodicDyadicBandModes k ⊆ E) →
      (∀ n ∈ retainedRegistryInputModes N E, M < frequencyMagnitude n →
        ∀ k, n ∈ periodicDyadicBandModes k → k ∈ cover) →
      ∀ (core : Set Phase), MeasurableSet core → ∀ {L δ : ℝ}, 0 < L → 0 ≤ δ →
      ∀ (a : Phase → ℝ) (ha : Measurable a), (∀ z, 0 ≤ a z) → ∀ ha₁ : ∀ z, |a z| ≤ 1,
      (∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) →
      (∀ z ∈ core, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ cover → 1 - a w ≤ δ) →
      ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ), (∀ k l m z, ‖w k l m z‖ ≤ 1) →
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let d (n : WaveVector) := if n ∈ D then c n else 0
      let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
      let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
      let f := periodicSolenoidalSectionSignal E hE₀ d
      let g := periodicSolenoidalSectionSignal E hE₀ lo
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
      let r := periodicSolenoidalSectionSignal E hE₀ hi - v
      let m := periodicDyadicLerayLocalizedModes E a ha ha₁ d
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let V := Real.sqrt (∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re)
      let G := Real.sqrt (∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n * ‖m n i‖) ^ 2)
      let U₁ (_ l _ : ℕ) : Set PacketTriple := {z | ((l : ℤ), z.2.1) ∈ core}
      let U₀ (k _ _ : ℕ) : Set PacketTriple := {z | ((k : ℤ), z.1) ∈ core}
      ‖periodicDyadicConvectionAnalysisSum S ![g, r, v] (fun k l m => (U₁ k l m).indicator (w k l m)) +
        periodicDyadicConvectionAnalysisSum S ![r, g, v] (fun k l m => (U₀ k l m).indicator (w k l m))‖ ≤
        C₁ * (C₀ * δ + C / L ^ order) * cellEnergy 0 u₀ * ((M * Real.sqrt M) * G + (M ^ 2 * Real.sqrt M) * V) := by
  obtain ⟨C₁, hC₁, hwork⟩ := hu.exists_recurrentFloor_highResidual_bound hν
  obtain ⟨C₀, hC₀, C, hC, hpower⟩ := hu.exists_recurrentFloor_highResidual_core_power hν order
  refine ⟨3 * C₁, by positivity, C₀, hC₀, C, hC, ?_⟩
  intro t ht K cover hKcover M hM hKM S N E hE₀ hE hcover core hcore L δ hL hδ a ha ha₀ ha₁ haK hnear w hw
    c D d lo hi f g v r m Q V G U₁ U₀
  let A := C₀ * δ + C / L ^ order
  let B := Real.sqrt (cellEnergy 0 u₀)
  let R := 3 * A * B
  have hA : 0 ≤ A := add_nonneg (mul_nonneg hC₀ hδ) (div_nonneg hC (pow_nonneg hL.le _))
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) hA) (Real.sqrt_nonneg _)
  have hRpow := hpower t ht K cover hKcover M hKM N E hE₀ hE hcover core hcore hL hδ a ha ha₀ ha₁ haK hnear
  have hsel (U : Set PacketTriple) (k l m : ℕ) (z : PacketTriple) : ‖U.indicator (w k l m) z‖ ≤ 1 := by
    classical
    by_cases hz : z ∈ U
    · simpa only [indicator_of_mem hz] using hw k l m z
    · simp [indicator_of_notMem hz]
  have hsupport (U : Set PacketTriple) (k l m : ℕ) (z : PacketTriple) (hz : U.indicator (w k l m) z ≠ 0) : z ∈ U :=
    by_contra fun h => hz (indicator_of_notMem h _)
  let w₁ (k l m : ℕ) := (U₁ k l m).indicator (w k l m)
  let w₀ (k l m : ℕ) := (U₀ k l m).indicator (w k l m)
  have hb := hwork t ht K M hM hKM S N E hE₀ a ha ha₁ ha₀ haK core hcore w₁ w₀
    (fun k l m => hsel (U₁ k l m) k l m) (fun k l m => hsel (U₀ k l m) k l m)
    (fun k l m z => hsupport (U₁ k l m) k l m z) (fun k l m z => hsupport (U₀ k l m) k l m z) R hR hRpow
  refine (norm_add_le _ _).trans (hb.trans_eq ?_)
  change C₁ * B * R * ((M * Real.sqrt M) * G + (M ^ 2 * Real.sqrt M) * V) = _
  rw [show C₁ * B * R = (3 * C₁) * A * B ^ 2 by dsimp only [R]; ring, Real.sq_sqrt (cellEnergy_nonneg 0 u₀)]

/-- A single finite source test for the near-floor work and the two
    residual contributions outside the retained core. -/
noncomputable def periodicFloorRemainderSourceTest (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (core : Set Phase) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) : PhysicalPeriodicSource :=
  let D := retainedRegistryInputModes N E
  let Dₗ := D.filter (fun n => frequencyMagnitude n ≤ M)
  let Dₕ := D.filter (fun n => M < frequencyMagnitude n)
  let Aₗ := Dₗ.product (Finset.univ : Finset (Fin 3))
  let Aₕ := Dₕ.product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
  let w₁ (k l m : ℕ) := ({z : PacketTriple | ((l : ℤ), z.2.1) ∈ core}ᶜ).indicator (w k l m)
  let w₀ (k l m : ℕ) := ({z : PacketTriple | ((k : ℤ), z.1) ∈ core}ᶜ).indicator (w k l m)
  finitePeriodicSourceTest 1 (Aₗ.product Aₗ) (periodicSectionSourceKernel S F F v w) +
    finitePeriodicSourceTest 1 (Aₗ.product Aₕ) (periodicSectionSourceKernel S F R v w₁) +
    finitePeriodicSourceTest 1 (Aₕ.product Aₗ) (periodicSectionSourceKernel S R F v w₀)

set_option maxHeartbeats 1350000 in
/-- The test recovers the remaining signed work at each regular slice. -/
theorem SolvesOn.floorRemainderSourceTest_pairing {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (K : Finset ℤ) (M : ℝ) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (core : Set Phase) (hcore : MeasurableSet core)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let D := retainedRegistryInputModes N E
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
    let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
    let g := periodicSolenoidalSectionSignal E hE₀ lo
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    let r := periodicSolenoidalSectionSignal E hE₀ hi - v
    let U₁ (_ l _ : ℕ) : Set PacketTriple := {z | ((l : ℤ), z.2.1) ∈ core}
    let U₀ (k _ _ : ℕ) : Set PacketTriple := {z | ((k : ℤ), z.1) ∈ core}
    ⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w c,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      periodicDyadicConvectionAnalysisBox S S (S.filter fun k => (2 : ℝ) ^ k < 4 * M) ![g, g, v] w +
      periodicDyadicConvectionAnalysisSum S ![g, r, v] (fun k l m => (U₁ k l m)ᶜ.indicator (w k l m)) +
      periodicDyadicConvectionAnalysisSum S ![r, g, v] (fun k l m => (U₀ k l m)ᶜ.indicator (w k l m)) := by
  intro c D d lo hi g v r U₁ U₀
  let Dₗ := D.filter (fun n => frequencyMagnitude n ≤ M)
  let Dₕ := D.filter (fun n => M < frequencyMagnitude n)
  let Aₗ := Dₗ.product (Finset.univ : Finset (Fin 3))
  let Aₕ := Dₕ.product (Finset.univ : Finset (Fin 3))
  let F := periodicSolenoidalSectionLinear E hE₀
  let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
  let w₁ (k l m : ℕ) := (U₁ k l m)ᶜ.indicator (w k l m)
  let w₀ (k l m : ℕ) := (U₀ k l m)ᶜ.indicator (w k l m)
  have hDₗ : (0 : WaveVector) ∉ Dₗ := fun h => hE₀ (Finset.filter_subset _ _ (Finset.filter_subset _ _ h))
  have hDₕ : (0 : WaveVector) ∉ Dₕ := fun h => hE₀ (Finset.filter_subset _ _ (Finset.filter_subset _ _ h))
  have hlo : (fun n => if n ∈ Dₗ then c n else 0) = lo := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M <;> simp [Dₗ, lo, d, hn]
  have hhi : (fun n => if n ∈ Dₕ then c n else 0) = hi := by
    funext n
    by_cases hn : frequencyMagnitude n ≤ M <;> simp [Dₕ, hi, d, hn, lt_of_not_ge]
  have hv := periodicLerayLocalizedSectionSignal_eq_remove_low_input K E hE₀ M hKM a ha ha₁ haK d
  change v = periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ hi at hv
  have hg : F lo = g := rfl
  have hr : R hi = r := by
    rw [show R hi = F hi - periodicLocalizedSectionLinear E hE₀ a ha ha₁ hi from rfl,
      periodicLocalizedSectionLinear_apply, ← hv]
    rfl
  have hg₀ (i : Fin 3) (n : WaveVector) (hn : M < frequencyMagnitude n) :
      UnitAddTorus.mFourierCoeff (g i : PeriodicSignalL2) n = 0 := by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => lerayMode k (lo k) i)) n = 0
    simp [mFourierCoeff_periodicModeSynthesis, lo, hn.not_ge]
  have hU₁ (k l m : ℕ) : MeasurableSet (U₁ k l m) :=
    hcore.preimage (measurable_const.prodMk (measurable_fst.comp measurable_snd))
  have hU₀ (k l m : ℕ) : MeasurableSet (U₀ k l m) := hcore.preimage (measurable_const.prodMk measurable_fst)
  have hnorm (U : Set PacketTriple) (k l m : ℕ) (z : PacketTriple) : ‖U.indicator (w k l m) z‖ ≤ 1 := by
    classical
    by_cases hz : z ∈ U
    · simpa only [indicator_of_mem hz] using hw₁ k l m z
    · simp [indicator_of_notMem hz]
  let P := normalizedFourierSourceAt hu zero_lt_one 0 t
  have hll : ⟪finitePeriodicSourceTest 1 (Aₗ.product Aₗ) (periodicSectionSourceKernel S F F v w), P⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S ![g, g, v] w := by
    have h := hu.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest ht S Dₗ Dₗ hDₗ hDₗ F F v w hw hw₁
    change _ = periodicDyadicConvectionAnalysisSum S
      ![F (fun n => if n ∈ Dₗ then c n else 0), F (fun n => if n ∈ Dₗ then c n else 0), v] w at h
    rwa [hlo, hg] at h
  have hlh : ⟪finitePeriodicSourceTest 1 (Aₗ.product Aₕ) (periodicSectionSourceKernel S F R v w₁), P⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S ![g, r, v] w₁ := by
    have h := hu.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest ht S Dₗ Dₕ hDₗ hDₕ F R v w₁
      (fun k l m => (hw k l m).indicator (hU₁ k l m).compl) (fun k l m => hnorm (U₁ k l m)ᶜ k l m)
    change _ = periodicDyadicConvectionAnalysisSum S
      ![F (fun n => if n ∈ Dₗ then c n else 0), R (fun n => if n ∈ Dₕ then c n else 0), v] w₁ at h
    rwa [hlo, hhi, hg, hr] at h
  have hhl : ⟪finitePeriodicSourceTest 1 (Aₕ.product Aₗ) (periodicSectionSourceKernel S R F v w₀), P⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S ![r, g, v] w₀ := by
    have h := hu.periodicSectionInputAnalysisSum_eq_inner_finiteSourceTest ht S Dₕ Dₗ hDₕ hDₗ R F v w₀
      (fun k l m => (hw k l m).indicator (hU₀ k l m).compl) (fun k l m => hnorm (U₀ k l m)ᶜ k l m)
    change _ = periodicDyadicConvectionAnalysisSum S
      ![R (fun n => if n ∈ Dₕ then c n else 0), F (fun n => if n ∈ Dₗ then c n else 0), v] w₀ at h
    rwa [hlo, hhi, hg, hr] at h
  change ⟪finitePeriodicSourceTest 1 (Aₗ.product Aₗ) (periodicSectionSourceKernel S F F v w) +
    finitePeriodicSourceTest 1 (Aₗ.product Aₕ) (periodicSectionSourceKernel S F R v w₁) +
    finitePeriodicSourceTest 1 (Aₕ.product Aₗ) (periodicSectionSourceKernel S R F v w₀), P⟫_ℂ = _
  rw [inner_add_left, inner_add_left, hll, hlh, hhl, periodicDyadicConvectionAnalysisSum_two_low_eq_near_floor S M g v hg₀ w hw₁]

/-- The localized transport and estimated core work leave exactly the
    finite remainder test in the original floor pairing. -/
theorem SolvesOn.floorMixedRegistrySourceTest_pairing_eq_core_add_remainder {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (K : Finset ℤ) (M : ℝ) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0)
    (core : Set Phase) (hcore : MeasurableSet core)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let D := retainedRegistryInputModes N E
    let d (n : WaveVector) := if n ∈ D then c n else 0
    let lo (n : WaveVector) := if frequencyMagnitude n ≤ M then d n else 0
    let hi (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d n
    let g := periodicSolenoidalSectionSignal E hE₀ lo
    let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
    let r := periodicSolenoidalSectionSignal E hE₀ hi - v
    let U₁ (_ l _ : ℕ) : Set PacketTriple := {z | ((l : ℤ), z.2.1) ∈ core}
    let U₀ (k _ _ : ℕ) : Set PacketTriple := {z | ((k : ℤ), z.1) ∈ core}
    let P := normalizedFourierSourceAt hu zero_lt_one 0 t
    ⟪periodicFloorMixedRegistrySourceTest M S N E hE₀ a ha ha₁ false w c, P⟫_ℂ =
      periodicDyadicConvectionAnalysisSum S ![g, v, v] w +
      periodicDyadicConvectionAnalysisSum S ![g, r, v] (fun k l m => (U₁ k l m).indicator (w k l m)) +
      periodicDyadicConvectionAnalysisSum S ![r, g, v] (fun k l m => (U₀ k l m).indicator (w k l m)) +
      ⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w c, P⟫_ℂ := by
  intro c D d lo hi g v r U₁ U₀ P
  have h := hu.floorMixedRegistrySourceTest_pairing_split_residual_core ht K M hKM S N E hE₀ a ha ha₁ haK core hcore w hw hw₁
  change _ = periodicDyadicConvectionAnalysisSum S ![g, v, v] w +
    periodicDyadicConvectionAnalysisSum S ![g, r, v] (fun k l m => (U₁ k l m).indicator (w k l m)) +
    periodicDyadicConvectionAnalysisSum S ![r, g, v] (fun k l m => (U₀ k l m).indicator (w k l m)) +
    periodicDyadicConvectionAnalysisBox S S (S.filter fun k => (2 : ℝ) ^ k < 4 * M) ![g, g, v] w +
    periodicDyadicConvectionAnalysisSum S ![g, r, v] (fun k l m => (U₁ k l m)ᶜ.indicator (w k l m)) +
    periodicDyadicConvectionAnalysisSum S ![r, g, v] (fun k l m => (U₀ k l m)ᶜ.indicator (w k l m)) at h
  have hrem := hu.floorRemainderSourceTest_pairing ht K M hKM S N E hE₀ a ha ha₁ haK core hcore w hw hw₁
  change _ = periodicDyadicConvectionAnalysisBox S S (S.filter fun k => (2 : ℝ) ^ k < 4 * M) ![g, g, v] w +
    periodicDyadicConvectionAnalysisSum S ![g, r, v] (fun k l m => (U₁ k l m)ᶜ.indicator (w k l m)) +
    periodicDyadicConvectionAnalysisSum S ![r, g, v] (fun k l m => (U₀ k l m)ᶜ.indicator (w k l m)) at hrem
  rw [h, hrem]
  abel

set_option maxHeartbeats 1100000 in
theorem SolvesOn.continuousOn_floorRemainderSourcePairing {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hs : s < T) (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (core : Set Phase) (hcore : MeasurableSet core)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) :
    ContinuousOn (fun t => ⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core w
      (velocityFourierCoeff (fun x => u (x, t))), normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ) (Icc r s) := by
  let D := retainedRegistryInputModes N E
  let Dₗ := D.filter (fun n => frequencyMagnitude n ≤ M)
  let Dₕ := D.filter (fun n => M < frequencyMagnitude n)
  let Aₗ := Dₗ.product (Finset.univ : Finset (Fin 3))
  let Aₕ := Dₕ.product (Finset.univ : Finset (Fin 3))
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
  let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (d t)
  let F := periodicSolenoidalSectionLinear E hE₀
  let R := F - periodicLocalizedSectionLinear E hE₀ a ha ha₁
  let U₁ (_ l _ : ℕ) : Set PacketTriple := {z | ((l : ℤ), z.2.1) ∈ core}
  let U₀ (k _ _ : ℕ) : Set PacketTriple := {z | ((k : ℤ), z.1) ∈ core}
  let w₁ (k l m : ℕ) := (U₁ k l m)ᶜ.indicator (w k l m)
  let w₀ (k l m : ℕ) := (U₀ k l m)ᶜ.indicator (w k l m)
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r s) :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) (Icc r s) := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using hc n
    · simp only [d, if_neg hn]
      exact continuousOn_const
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d hd
  have hDₗ : (0 : WaveVector) ∉ Dₗ := fun h => hE₀ (Finset.filter_subset _ _ (Finset.filter_subset _ _ h))
  have hDₕ : (0 : WaveVector) ∉ Dₕ := fun h => hE₀ (Finset.filter_subset _ _ (Finset.filter_subset _ _ h))
  have hU₁ (k l m : ℕ) : MeasurableSet (U₁ k l m) :=
    hcore.preimage (measurable_const.prodMk (measurable_fst.comp measurable_snd))
  have hU₀ (k l m : ℕ) : MeasurableSet (U₀ k l m) := hcore.preimage (measurable_const.prodMk measurable_fst)
  have hnorm (U : Set PacketTriple) (k l m : ℕ) (z : PacketTriple) : ‖U.indicator (w k l m) z‖ ≤ 1 := by
    classical
    by_cases hz : z ∈ U
    · simpa only [indicator_of_mem hz] using hw₁ k l m z
    · simp [indicator_of_notMem hz]
  let P (t : ℝ) := normalizedFourierSourceAt hu zero_lt_one 0 t
  have htest (D₀ D₁ : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D₀) (hD₁ : (0 : WaveVector) ∉ D₁)
      (L₀ L₁ : (WaveVector → ComplexVelocity) →ₗ[ℂ] (Fin 3 → PeriodicMeanZeroL2))
      (w' : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hwm : ∀ k l m, Measurable (w' k l m))
      (hwn : ∀ k l m z, ‖w' k l m z‖ ≤ 1) :
      let J := (D₀.product (Finset.univ : Finset (Fin 3))).product (D₁.product (Finset.univ : Finset (Fin 3)))
      ContinuousOn (fun t => ⟪finitePeriodicSourceTest 1 J (periodicSectionSourceKernel S L₀ L₁ (v t) w'), P t⟫_ℂ) (Icc r s) := by
    intro J
    have hJ (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
      have hm : z.1.1 ∈ D₀ ∧ z.2.1 ∈ D₁ := by simpa [J] using hz
      exact ⟨fun h => hD₀ (h ▸ hm.1), fun h => hD₁ (h ▸ hm.2)⟩
    have hsum : ContinuousOn (fun t => ∑ z ∈ J, c t z.1.1 z.1.2 * c t z.2.1 z.2.2 *
        periodicSectionSourceKernel S L₀ L₁ (v t) w' z) (Icc r s) := by
      apply continuousOn_finset_sum
      intro z _
      exact (((continuous_apply _).comp_continuousOn (hc z.1.1)).mul
        ((continuous_apply _).comp_continuousOn (hc z.2.1))).mul
        (continuousOn_periodicSectionSourceKernel S L₀ L₁ v hv w' hwm hwn z)
    refine hsum.congr fun t ht => ?_
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have ht' : physicalTime 1 0 t ∈ Ico 0 T := by rw [hclock]; exact ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
    simpa only [c, P, hclock] using hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt zero_lt_one ht' J hJ
      (periodicSectionSourceKernel S L₀ L₁ (v t) w')
  change ContinuousOn (fun t => ⟪finitePeriodicSourceTest 1 (Aₗ.product Aₗ) (periodicSectionSourceKernel S F F (v t) w) +
    finitePeriodicSourceTest 1 (Aₗ.product Aₕ) (periodicSectionSourceKernel S F R (v t) w₁) +
    finitePeriodicSourceTest 1 (Aₕ.product Aₗ) (periodicSectionSourceKernel S R F (v t) w₀), P t⟫_ℂ) (Icc r s)
  simp only [inner_add_left]
  exact ((htest Dₗ Dₗ hDₗ hDₗ F F w hw hw₁).add
    (htest Dₗ Dₕ hDₗ hDₕ F R w₁ (fun k l m => (hw k l m).indicator (hU₁ k l m).compl)
      (fun k l m => hnorm (U₁ k l m)ᶜ k l m))).add
    (htest Dₕ Dₗ hDₕ hDₗ R F w₀ (fun k l m => (hw k l m).indicator (hU₀ k l m).compl)
      (fun k l m => hnorm (U₀ k l m)ᶜ k l m))

/-- A strict terminal excess in a finite floor registry produces a first
    crossing of one of its actual signed source pairings. -/
theorem SolvesOn.exists_first_floorRemainderRegistry_crossing {ι : Type*} {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (core : Set Phase) (hcore : MeasurableSet core)
    (J : Finset ι) (w : ι → ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ i ∈ J, ∀ k l m, Measurable (w i k l m)) (hw₁ : ∀ i ∈ J, ∀ k l m z, ‖w i k l m z‖ ≤ 1)
    (τ : ι → ℝ) (hτ : ∀ i ∈ J, 0 < τ i) :
    let run (i : ι) (q : ℝ) := ∫ t in r..q, (⟪periodicFloorRemainderSourceTest M S N E hE₀ a ha ha₁ core (w i)
      (velocityFourierCoeff (fun x => u (x, t))), normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re
    (∃ i ∈ J, τ i < |run i s|) →
      ∃ i ∈ J, ∃ q ∈ Ioo r s, |run i q| = τ i ∧ ∀ j ∈ J, ∀ t ∈ Ico r q, |run j t| < τ j := by
  intro run hbad
  refine exists_first_registry_crossing_of_strict_terminal hrs J run τ hτ ?_ (fun _ _ => intervalIntegral.integral_same) hbad
  intro i hi
  have h := Complex.continuous_re.comp_continuousOn
    (hu.continuousOn_floorRemainderSourcePairing hr hs M S N E hE₀ a ha ha₁ core hcore (w i) (hw i hi) (hw₁ i hi))
  have hint := h.intervalIntegrable_of_Icc (μ := volume) hrs
  simpa only [uIcc_of_le hrs] using
    intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc : r ∈ uIcc r s)

end NavierStokes
