import PeriodicRecordedAffineAnnularFourierFrontier
import PeriodicRecurrentResetThreshold

open MeasureTheory Set

namespace NavierStokes

private theorem highVelocityEnergy_le_of_cutoff_le {v : Space → Space}
    (hv : SmoothPeriodicSolenoidal v) {a b : ℝ} (hab : a ≤ b) :
    highVelocityEnergy v b ≤ highVelocityEnergy v a := by
  have hSum := (velocityModeEnergy_hasSum hv.1.continuous hv.2.1 0).summable
  have hs (c : ℝ) : Summable (fun k => if c ≤ frequencyMagnitude k then velocityModeEnergy v k else 0) :=
    hSum.of_nonneg_of_le (fun k => by split <;> simp [velocityModeEnergy_nonneg])
      (fun k => by split <;> simp [velocityModeEnergy_nonneg])
  exact (hs b).tsum_le_tsum (fun k => by
    by_cases h : b ≤ frequencyMagnitude k
    · simp only [if_pos h, if_pos (hab.trans h), le_refl]
    · rw [if_neg h]
      split <;> simp [velocityModeEnergy_nonneg]) (hs a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9700000 in
/-- When the terminal annulus exceeds its cap, run the recurrent signed
    queue on the actual earlier Fourier record. Additional modes from
    that same annulus enter the initial seed set at the original reset. -/
theorem SolvesOn.exists_annular_energyCap_or_recurrentBlockBandExit_of_small_tail_with_seed_padding
    {T ν lo hi : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) (hlo : 0 < lo) (hhi : lo ≤ hi) (base : Space) :
    let R := 4 * hi / lo
    let detector := fourierFrontierEnergy ν / R / 4
    let charge := detector / 8
    ∃ physical > (0 : ℝ), ∃ testConstant > (0 : ℝ), ∃ aboveTestConstant > (0 : ℝ),
    ∀ {reset : ℝ}, reset ∈ Ico 0 T → (dissipationMeasure T ν 0 u (Ioo reset T)).toReal < physical →
    ∃ B > (0 : ℝ), ∃ M ≥ (2 : ℝ), ∀ {scale q hit : ℝ}, M ≤ lo * scale → reset ≤ q → q < hit → hit < T →
      ∀ O : Finset WaveVector, (∀ k ∈ O, 4 * (lo * scale) ≤ frequencyMagnitude k ∧
        frequencyMagnitude k ≤ 4 * (hi * scale)) →
      ∀ extra ⊆ O,
      (∀ t ∈ Icc reset q, scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, t)) k ≤ B ^ 2) ∨
      ∃ w : FourierFrontierInterval (T := T) (ν := ν) u base,
        reset < w.paid.left ∧ w.paid.right < q ∧ lo * scale ≤ w.paid.scale ∧ w.paid.scale ≤ 4 * (hi * scale) ∧
        (∃ j : ℤ, w.paid.scale = periodicDyadicScale j ∧ w.output = periodicDyadicBandModes j) ∧
        let floor := (lo * scale) ^ (5 / 9 : ℝ) / 4
        Nonempty (RecurrentBlockBandExit hu reset w.paid.right (lo * scale) (3072 * R) floor charge
          detector testConstant aboveTestConstant (w.output ∪ extra)) := by
  classical
  intro R detector charge
  have hR : 0 < R := div_pos (mul_pos (by norm_num) (hlo.trans_le hhi)) hlo
  have hD : 0 < detector := div_pos (div_pos (fourierFrontierEnergy_pos hν) hR) (by norm_num)
  have hd : 0 < charge := div_pos hD (by norm_num)
  obtain ⟨C, hC, testConstant, hTest, aboveTestConstant, hAbove, hExit⟩ :=
    hu.exists_recurrentBlockBandExit_of_small_tail_with_taylor_tolerance hν hu₀ hmean
  let physical := ν * (charge / 4) / (C * ((3072 * R) ^ 2 * Real.sqrt (3072 * R)) * Real.sqrt detector)
  have hPhysical : 0 < physical := by dsimp only [physical]; positivity
  refine ⟨physical, hPhysical, testConstant, hTest, aboveTestConstant, hAbove, ?_⟩
  intro reset hr hTail
  have hmean₀ : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
  obtain ⟨B, hB, M₀, hM₀, hAlt⟩ := hu.exists_annular_energyCap_or_earlier_fourierFrontier hν hmean₀ hr hlo hhi base
  let M := max M₀ (hu.recurrentResetThreshold hr detector)
  refine ⟨B, hB, M, hM₀.trans (le_max_left _ _), ?_⟩
  intro scale q hit hScale hRq hQhit hHit O hO extra hExtra
  have hLarge : M₀ ≤ lo * scale := (le_max_left _ _).trans hScale
  rcases hAlt hLarge hRq hQhit hHit O hO with hCap | ⟨w, hLeft, hEarlier, _, hLower, hUpper, hBand⟩
  · exact Or.inl hCap
  let L := lo * scale
  let floor := L ^ (5 / 9 : ℝ) / 4
  have hL : 1 ≤ L := one_le_two.trans (hM₀.trans hLarge)
  have hLpos := zero_lt_one.trans_le hL
  have hRatio : w.paid.scale ≤ R * L := hUpper.trans_eq (by dsimp only [R, L]; field_simp [hlo.ne'])
  have hFloor : 4 * floor ≤ w.parameter ^ (3 : ℕ) := by
    dsimp only [floor]
    rw [show 4 * (L ^ (5 / 9 : ℝ) / 4) = L ^ (5 / 9 : ℝ) by ring]
    calc
      _ ≤ L ^ (3 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ ≤ w.paid.scale ^ (3 / 5 : ℝ) := Real.rpow_le_rpow hLpos.le hLower (by norm_num)
      _ = _ := by
        rw [w.scaleEq, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans w.parameterGeOne)]
        norm_num
  have hResetFloor : RecurrentBlockBandExit.heatInputFloor L / 4 ≤ floor :=
    RecurrentBlockBandExit.heatInputFloor_div_four_le_recurrent_floor hL
  have hResetSmall := hu.recurrent_reset_energy_of_large_root hr hD ((le_max_right _ _).trans hScale) hResetFloor
  have hSmall : L * highVelocityEnergy (fun x => u (x, reset)) floor ≤ detector / 8 := by
    have hf : min floor (RecurrentBlockBandExit.heatInputFloor L / 4) / 2 ≤ floor :=
      (div_le_self (le_min (by positivity) (by unfold RecurrentBlockBandExit.heatInputFloor; positivity)) (by norm_num)).trans
        (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left
      (highVelocityEnergy_le_of_cutoff_le (hu.smoothPeriodicSolenoidal_slice hr) hf) hLpos.le).trans hResetSmall
  have hZero : (0 : WaveVector) ∉ w.output := by
    obtain ⟨j, _, hOut⟩ := hBand
    rw [hOut]
    exact periodicDyadicBandModes_zero_notMem j
  have hSeed (k : WaveVector) (hk : k ∈ w.output) :
      4 * floor < frequencyMagnitude k ∧ frequencyMagnitude k < 768 * (R * L) :=
    ⟨hFloor.trans_lt (w.aboveResetCutoff k hk), (w.belowOutputCutoff k hk).trans_le
      (mul_le_mul_of_nonneg_left hRatio (by norm_num))⟩
  have hFloorL : 4 * floor ≤ L := by
    dsimp only [floor]
    rw [show 4 * (L ^ (5 / 9 : ℝ) / 4) = L ^ (5 / 9 : ℝ) by ring]
    exact (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (5 / 9 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hUpperL : 4 * (hi * scale) = R * L := by
    dsimp only [R, L]
    field_simp [hlo.ne']
  have hSeedPad (k : WaveVector) (hk : k ∈ w.output ∪ extra) :
      4 * floor < frequencyMagnitude k ∧ frequencyMagnitude k < 768 * (R * L) := by
    rcases Finset.mem_union.mp hk with hk | hk
    · exact hSeed k hk
    obtain ⟨hLower, hUpper⟩ := hO k (hExtra hk)
    exact ⟨(hFloorL.trans_lt (by linarith only [hLpos] : L < 4 * L)).trans_le hLower,
      (hUpper.trans_eq hUpperL).trans_lt (by linarith only [mul_pos hR hLpos])⟩
  have hZeroPad : (0 : WaveVector) ∉ w.output ∪ extra := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hZero h
    have hLower := (hO 0 (hExtra h)).1
    rw [show frequencyMagnitude 0 = 0 from by simp [frequencyMagnitude, waveLengthSq]] at hLower
    linarith only [hLower, hLpos]
  let ε := charge / 32 / L
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hGap : detector / 8 + 2 * charge < detector := by
    dsimp only [charge]
    linarith only [hD]
  obtain ⟨e, _⟩ := hExit w hr.1 (hLeft.trans w.paid.leftLtRight) hL hR hd hRatio hFloor hSmall
    (w.output ∪ extra) Finset.subset_union_left hZeroPad hSeedPad 1 (by decide) ε hε le_rfl hGap hTail
  exact Or.inr ⟨w, hLeft, hEarlier, hLower, hUpper, hBand, ⟨e⟩⟩

/-- The annular recurrent entry with exactly the earlier Fourier output
    as its initial seed set. -/
theorem SolvesOn.exists_annular_energyCap_or_recurrentBlockBandExit_of_small_tail
    {T ν lo hi : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) (hlo : 0 < lo) (hhi : lo ≤ hi) (base : Space) :
    let R := 4 * hi / lo
    let detector := fourierFrontierEnergy ν / R / 4
    let charge := detector / 8
    ∃ physical > (0 : ℝ), ∃ testConstant > (0 : ℝ), ∃ aboveTestConstant > (0 : ℝ),
    ∀ {reset : ℝ}, reset ∈ Ico 0 T → (dissipationMeasure T ν 0 u (Ioo reset T)).toReal < physical →
    ∃ B > (0 : ℝ), ∃ M ≥ (2 : ℝ), ∀ {scale q hit : ℝ}, M ≤ lo * scale → reset ≤ q → q < hit → hit < T →
      ∀ O : Finset WaveVector, (∀ k ∈ O, 4 * (lo * scale) ≤ frequencyMagnitude k ∧
        frequencyMagnitude k ≤ 4 * (hi * scale)) →
      (∀ t ∈ Icc reset q, scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, t)) k ≤ B ^ 2) ∨
      ∃ w : FourierFrontierInterval (T := T) (ν := ν) u base,
        reset < w.paid.left ∧ w.paid.right < q ∧ lo * scale ≤ w.paid.scale ∧ w.paid.scale ≤ 4 * (hi * scale) ∧
        (∃ j : ℤ, w.paid.scale = periodicDyadicScale j ∧ w.output = periodicDyadicBandModes j) ∧
        let floor := (lo * scale) ^ (5 / 9 : ℝ) / 4
        Nonempty (RecurrentBlockBandExit hu reset w.paid.right (lo * scale) (3072 * R) floor charge
          detector testConstant aboveTestConstant w.output) := by
  intro R detector charge
  obtain ⟨physical, hp, test, ht, above, ha, hEntry⟩ :=
    hu.exists_annular_energyCap_or_recurrentBlockBandExit_of_small_tail_with_seed_padding hν hu₀ hmean hlo hhi base
  refine ⟨physical, hp, test, ht, above, ha, ?_⟩
  intro reset hr hTail
  obtain ⟨B, hB, M, hM, hAlt⟩ := hEntry hr hTail
  refine ⟨B, hB, M, hM, ?_⟩
  intro scale q hit hScale hRq hQhit hHit O hO
  simpa only [Finset.union_empty] using hAlt hScale hRq hQhit hHit O hO ∅ (Finset.empty_subset O)

#print axioms SolvesOn.exists_annular_energyCap_or_recurrentBlockBandExit_of_small_tail_with_seed_padding
#print axioms SolvesOn.exists_annular_energyCap_or_recurrentBlockBandExit_of_small_tail

end NavierStokes
