import PeriodicAffineHighReceiverOutputMask

namespace NavierStokes

/-- The smooth Fourier multiplier of a finite collection of dyadic
    bands is the sum of their squared partition weights. -/
noncomputable def periodicDyadicOutputMultiplier (J : Finset ℤ) (q : WaveVector) : ℂ :=
  (↑(∑ j ∈ J, periodicDyadicBand j q ^ 2) : ℂ)

theorem periodicDyadicOutputMultiplier_ofReal_re (J : Finset ℤ) (q : WaveVector) :
    ((periodicDyadicOutputMultiplier J q).re : ℂ) = periodicDyadicOutputMultiplier J q := by
  simp only [periodicDyadicOutputMultiplier, Complex.ofReal_re]

theorem norm_periodicDyadicOutputMultiplier_le_one (J : Finset ℤ) (q : WaveVector) :
    ‖periodicDyadicOutputMultiplier J q‖ ≤ 1 := by
  rw [periodicDyadicOutputMultiplier, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  by_cases hq : q = 0
  · subst q
    have hzero : (∑ j ∈ J, periodicDyadicBand j 0 ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ =>
        by simp [periodicDyadicBand_eq_zero_of_notMem (periodicDyadicBandModes_zero_notMem j)]
    simp only [hzero, zero_le_one]
  · apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    calc
      _ = ∑ j ∈ J, periodicBandWeight (periodicDyadicBandModes j) (periodicDyadicBand j) q := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
        exact Finset.sum_congr rfl fun j _ => (periodicBandWeight_periodicDyadicBand_eq j q).symm
      _ ≤ ∑' j, periodicBandWeight (periodicDyadicBandModes j) (periodicDyadicBand j) q :=
        ENNReal.sum_le_tsum J
      _ = ENNReal.ofReal 1 := (tsum_periodicDyadicBandWeight_eq_one hq).trans ENNReal.ofReal_one.symm

private theorem periodicDyadicOutputMultiplier_eq_zero_of_no_active_band
    (J : Finset ℤ) (q : WaveVector) (h : ∀ j ∈ J, q ∉ periodicDyadicBandModes j) :
    periodicDyadicOutputMultiplier J q = 0 := by
  have hz : (∑ j ∈ J, periodicDyadicBand j q ^ 2) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [periodicDyadicBand_eq_zero_of_notMem (h j hj)]
  simp [periodicDyadicOutputMultiplier, hz]

/-- Pad the section to contain the support of the smooth output cover.
    The padded output frequencies are at most four times the initial cap. -/
theorem exists_padded_periodicDyadicOutput_cover
    {R : ℝ} (hR : 0 ≤ R) (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D)
    (hD : ∀ q ∈ D, frequencyMagnitude q ≤ R) :
    ∃ (J : Finset ℤ) (E : Finset WaveVector), (0 : WaveVector) ∉ E ∧ D ⊆ E ∧
      (∀ q ∈ D, ∀ j, q ∈ periodicDyadicBandModes j → j ∈ J) ∧
      (∀ q ∈ E, frequencyMagnitude q ≤ 4 * R) ∧
      (∀ q ∉ E, periodicDyadicOutputMultiplier J q = 0) := by
  classical
  obtain ⟨K, hK⟩ := exists_periodicDyadicScaleCover D
  let J := K.filter (fun j => periodicDyadicScale j ≤ R)
  let E := D ∪ J.biUnion periodicDyadicBandModes
  refine ⟨J, E, ?_, Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hD₀ h
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
      exact periodicDyadicBandModes_zero_notMem j hj
  · intro q hq j hj
    exact Finset.mem_filter.mpr ⟨hK q hq j hj, (mem_periodicDyadicBandModes.mp hj).1.le.trans (hD q hq)⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact (hD q hq).trans (by linarith)
    · obtain ⟨j, hjJ, hj⟩ := Finset.mem_biUnion.mp hq
      exact (mem_periodicDyadicBandModes.mp hj).2.le.trans
        (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hjJ).2 (by norm_num))
  · intro q hq
    apply periodicDyadicOutputMultiplier_eq_zero_of_no_active_band
    intro j hj hBand
    exact hq (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hBand⟩))

/-- Splitting the smooth cover at scale P/4 keeps the low multiplier
    below P and the high multiplier above P/4. Both are contractive. -/
theorem periodicDyadicOutputMultiplier_split_collar (J : Finset ℤ) (P : ℝ) :
    let low := J.filter (fun j => 4 * periodicDyadicScale j ≤ P)
    let high := J \ low
    let wLow := periodicDyadicOutputMultiplier low
    let wHigh := periodicDyadicOutputMultiplier high
    periodicDyadicOutputMultiplier J - wLow = wHigh ∧
      (∀ q, ‖wLow q‖ ≤ 1) ∧ (∀ q, ‖wHigh q‖ ≤ 1) ∧
      (∀ q, P < frequencyMagnitude q → wLow q = 0) ∧
      (∀ q, frequencyMagnitude q ≤ P / 4 → wHigh q = 0) := by
  classical
  intro low high wLow wHigh
  have hSub : low ⊆ J := Finset.filter_subset _ _
  refine ⟨?_, norm_periodicDyadicOutputMultiplier_le_one low, norm_periodicDyadicOutputMultiplier_le_one high, ?_, ?_⟩
  · funext q
    change (↑(∑ j ∈ J, periodicDyadicBand j q ^ 2) : ℂ) -
      ↑(∑ j ∈ low, periodicDyadicBand j q ^ 2) = ↑(∑ j ∈ high, periodicDyadicBand j q ^ 2)
    rw [← Complex.ofReal_sub]
    congr 1
    have h := Finset.sum_sdiff hSub (f := fun j => periodicDyadicBand j q ^ 2)
    change (∑ j ∈ high, periodicDyadicBand j q ^ 2) + ∑ j ∈ low, periodicDyadicBand j q ^ 2 =
      ∑ j ∈ J, periodicDyadicBand j q ^ 2 at h
    linarith only [h]
  · intro q hq
    apply periodicDyadicOutputMultiplier_eq_zero_of_no_active_band
    intro j hj hBand
    have hScale := (Finset.mem_filter.mp hj).2
    have hBand' := (mem_periodicDyadicBandModes.mp hBand).2
    linarith only [hq, hScale, hBand']
  · intro q hq
    apply periodicDyadicOutputMultiplier_eq_zero_of_no_active_band
    intro j hj hBand
    obtain ⟨hjJ, hjLow⟩ := Finset.mem_sdiff.mp hj
    have hScale : P < 4 * periodicDyadicScale j :=
      lt_of_not_ge (fun hs => hjLow (Finset.mem_filter.mpr ⟨hjJ, hs⟩))
    have hBand' := (mem_periodicDyadicBandModes.mp hBand).1
    linarith only [hq, hScale, hBand']

#print axioms exists_padded_periodicDyadicOutput_cover
#print axioms periodicDyadicOutputMultiplier_split_collar

end NavierStokes
