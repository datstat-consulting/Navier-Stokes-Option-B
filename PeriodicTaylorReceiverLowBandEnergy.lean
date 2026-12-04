import PeriodicTaylorReceiverCoefficientBound
import PeriodicLowFrequencyAffine

open MeasureTheory Set

namespace NavierStokes

local notation "ModeField" => WaveVector → ComplexVelocity

set_option maxHeartbeats 3500000 in
/-- A bounded Fourier multiplier can probe the retained two-low receiver
    with a constant uniform in the registry and shell cutoff. -/
theorem SolvesOn.exists_abs_floorLowLowReceiverCoeff_sum_le_lowBandEnergy
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) :
    ∃ C ≥ (0 : ℝ), ∀ {M t V P : ℝ} {N : ℕ} {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ},
      1 ≤ M → t ∈ Ico 0 T → 0 ≤ V → 0 ≤ P → ∀ (test : PeriodicRetainedTransitionTest K N E L),
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let low := D.filter (fun k => frequencyMagnitude k ≤ M)
      let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound (fun k => if k ∈ D then c k else 0)
      (∀ j, ‖v j‖ ≤ V) → ∀ (probe : WaveVector → ℂ), (∀ n ∈ low, ‖probe n‖ ≤ P) → ∀ j : Fin 3,
      |(∑ n ∈ low, periodicFloorLowLowReceiverCoeff M test.shells N E test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound test.selector c n j * probe n).re| ≤
          C * M ^ 6 * Real.sqrt (cellEnergy 0 u₀) * V * P := by
  classical
  obtain ⟨C, hC, hweighted⟩ := exists_norm_periodicSolenoidalInputAnalysisSum_le_weighted
  refine ⟨12 * C, by positivity, ?_⟩
  intro M t V P N K E L hM ht hV hP test c D low v hv probe hprobe j
  let F := periodicSolenoidalSectionLinear E test.zeroNotMem
  have hlowE : low ⊆ E := fun n hn => (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
  have hfreq (n : WaveVector) (hn : n ∈ low) : frequencyMagnitude n ≤ M := (Finset.mem_filter.mp hn).2
  have hcard : (low.card : ℝ) ≤ (5 * M) ^ 3 := by
    have hlow : low ⊆ annularCutoffModes M := fun n hn =>
      mem_annularCutoffModes.mpr ⟨fun heq => test.zeroNotMem (heq ▸ hlowE hn), hfreq n hn⟩
    exact (by exact_mod_cast Finset.card_le_card hlow :
      (low.card : ℝ) ≤ (annularCutoffModes M).card).trans (annularCutoffModes_card_le hM)
  let right : ModeField := fun n => if n ∈ low then c n else 0
  have hright (n : WaveVector) (hn : n ∉ low) : right n = 0 := if_neg hn
  let power (f : ModeField) := ∑ n ∈ E, ∑ i : Fin 3, (frequencyMagnitude n ^ 2 * ‖f n i‖) ^ 2
  have hpowers (f : ModeField) (hf : ∀ n ∉ low, f n = 0) :
      power f = ∑ n ∈ low, ∑ i : Fin 3, (frequencyMagnitude n ^ 2 * ‖f n i‖) ^ 2 := by
    exact (Finset.sum_subset hlowE (fun n _ hn => by simp [hf n hn])).symm
  have hreg := hu.smoothPeriodicSolenoidal_slice ht
  have hsum := velocityModeEnergy_hasSum hreg.1.continuous hreg.2.1 0
  have henergy : (∑ n ∈ low, velocityModeEnergy (fun x => u (x, t)) n) ≤ cellEnergy 0 u₀ :=
    (hsum.summable.sum_le_tsum low (fun n _ => velocityModeEnergy_nonneg _ n)).trans
      (hsum.tsum_eq.trans_le (cellEnergy_le_initial hu hν ht 0))
  have hrightPower : Real.sqrt (power right) ≤ M ^ 2 * Real.sqrt (cellEnergy 0 u₀) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      mul_pow, Real.sq_sqrt (cellEnergy_nonneg 0 u₀)]
    change power right ≤ _
    rw [hpowers right hright]
    calc
      _ ≤ ∑ n ∈ low, ∑ i : Fin 3, (M ^ 2 * ‖c n i‖) ^ 2 := by
        refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun i _ => ?_
        simp only [right, if_pos hn]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (frequencyMagnitude_nonneg _) (hfreq n hn) 2) (norm_nonneg _)) 2
      _ = (M ^ 2) ^ 2 * ∑ n ∈ low, velocityModeEnergy (fun x => u (x, t)) n := by
        simp only [mul_pow, Finset.mul_sum, velocityModeEnergy, c]
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
  let left : ModeField := fun n => if n ∈ low then Pi.single j (probe n) else 0
  have hleft (n : WaveVector) (hn : n ∉ low) : left n = 0 := if_neg hn
  have hleftPower : Real.sqrt (power left) ≤ 12 * M ^ 4 * P := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    change power left ≤ _
    rw [hpowers left hleft]
    have hsingle (n : WaveVector) (hn : n ∈ low) :
        (∑ i : Fin 3, (frequencyMagnitude n ^ 2 * ‖left n i‖) ^ 2) =
          (frequencyMagnitude n ^ 2 * ‖probe n‖) ^ 2 := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [left, hn]
      · intro i _ hij
        simp [left, hn, Pi.single_eq_of_ne hij]
    calc
      _ = ∑ n ∈ low, (frequencyMagnitude n ^ 2 * ‖probe n‖) ^ 2 := Finset.sum_congr rfl hsingle
      _ ≤ ∑ _ ∈ low, (M ^ 2 * P) ^ 2 := Finset.sum_le_sum fun n hn =>
        pow_le_pow_left₀ (by positivity) (mul_le_mul
          (pow_le_pow_left₀ (frequencyMagnitude_nonneg n) (hfreq n hn) 2) (hprobe n hn) (norm_nonneg _) (sq_nonneg _)) 2
      _ = (low.card : ℝ) * (M ^ 2 * P) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (5 * M) ^ 3 * (M ^ 2 * P) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ((5 * M) ^ 3 * (M ^ 2) ^ 2) * P ^ 2 := by ring
      _ ≤ (12 * M ^ 4) ^ 2 * P ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hpow : M ^ 7 ≤ M ^ 8 := pow_le_pow_right₀ hM (by norm_num)
        have hn : 0 ≤ M ^ 8 := by positivity
        nlinarith only [hpow, hn]
      _ = _ := by ring
  let form := periodicDyadicConvectionAnalysisSum test.shells ![F left, F right, v] test.selector
  have hidentity : (∑ n ∈ low, periodicFloorLowLowReceiverCoeff M test.shells N E test.zeroNotMem
      test.mask test.maskMeasurable test.maskBound test.selector c n j * probe n).re = form.re := by
    apply congrArg Complex.re
    dsimp only [form]
    rw [periodicSectionInputAnalysisSum_eq_sum_sourceKernel test.shells low low left right hleft hright F F v
      test.selector test.selectorMeasurable test.selectorBound]
    let A := low.product (Finset.univ : Finset (Fin 3))
    let g (z : (WaveVector × Fin 3) × (WaveVector × Fin 3)) :=
      left z.1.1 z.1.2 * right z.2.1 z.2.2 * periodicSectionSourceKernel test.shells F F v test.selector z
    change _ = ∑ z ∈ A.product A, g z
    calc
      _ = ∑ n ∈ low, ∑ i : Fin 3, ∑ y ∈ A, g ((n, i), y) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        symm
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · change (∑ y ∈ A, g ((n, j), y)) =
            (∑ y ∈ A, c y.1 y.2 * periodicSectionSourceKernel test.shells F F v test.selector ((n, j), y)) *
              probe n
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z hz => ?_
          have hzlow := (Finset.mem_product.mp hz).1
          simp only [g, left, if_pos hn, Pi.single_eq_same, right, if_pos hzlow]
          ring
        · intro i _ hij
          simp [g, left, hn, Pi.single_eq_of_ne hij]
      _ = ∑ z ∈ A, ∑ y ∈ A, g (z, y) :=
        (Finset.sum_product low (Finset.univ : Finset (Fin 3)) (fun z => ∑ y ∈ A, g (z, y))).symm
      _ = _ := (Finset.sum_product A A g).symm
  rw [hidentity]
  calc
    _ ≤ ‖form‖ := Complex.abs_re_le_norm _
    _ ≤ C * Real.sqrt (power left) * Real.sqrt (power right) * V :=
      hweighted test.shells E test.zeroNotMem left right v test.selector test.selectorBound V hV hv
    _ ≤ C * (12 * M ^ 4 * P) * (M ^ 2 * Real.sqrt (cellEnergy 0 u₀)) * V := by gcongr
    _ = _ := by ring

/-- Evaluate the two-low receiver using the weighted trilinear estimate.
    Its constant is uniform in the retained registry and shell cutoff. -/
theorem SolvesOn.exists_norm_periodicFloorLowLowReceiver_le_lowBandEnergy
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) :
    ∃ C ≥ (0 : ℝ), ∀ {M t V : ℝ} {N : ℕ} {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ},
      1 ≤ M → t ∈ Ico 0 T → 0 ≤ V → ∀ (test : PeriodicRetainedTransitionTest K N E L),
      let c := velocityFourierCoeff (fun x => u (x, t))
      let D := retainedRegistryInputModes N E
      let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound (fun k => if k ∈ D then c k else 0)
      (∀ j, ‖v j‖ ≤ V) → ∀ x : Space,
      ‖periodicFloorLowLowReceiver M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
        test.maskBound test.selector c x‖ ≤ C * M ^ 6 * Real.sqrt (cellEnergy 0 u₀) * V := by
  obtain ⟨C, hC, hprobe⟩ := hu.exists_abs_floorLowLowReceiverCoeff_sum_le_lowBandEnergy hν
  refine ⟨C, hC, ?_⟩
  intro M t V N K E L hM ht hV test c D v hv x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  simpa only [periodicFloorLowLowReceiver_eq_coeff_packet, realFourierPacket, Real.norm_eq_abs, mul_one] using
    hprobe hM ht hV zero_le_one test hv (fun n => modeCharacter (-n) x)
      (fun n _ => (norm_modeCharacter (-n) x).le) j

end NavierStokes
