import PeriodicAffineDyadicOutputGate
import PeriodicAffineCutoffAdjointSmallInput

open Set

namespace NavierStokes

/-- The retained input gate uses a finite sum of smooth squared dyadic
    weights. It is one throughout the interior annulus. -/
theorem exists_periodicDyadicRetainedInputGate {M R : ℝ} (hM : 0 < M) :
    ∃ J : Finset ℤ,
      let w (q : WaveVector) := (periodicDyadicOutputMultiplier J q).re
      (∀ q, 0 ≤ w q ∧ w q ≤ 1) ∧
      (∀ q, q ≠ 0 → 4 * M ≤ frequencyMagnitude q → frequencyMagnitude q ≤ R → w q = 1) ∧
      (∀ q, w q ≠ 0 → M < frequencyMagnitude q ∧ frequencyMagnitude q < 4 * R) := by
  classical
  let D := (annularCutoffModes R).filter (fun q => 4 * M ≤ frequencyMagnitude q)
  obtain ⟨K, hK⟩ := exists_periodicDyadicScaleCover D
  let J := K.filter (fun j => M < periodicDyadicScale j ∧ periodicDyadicScale j ≤ R)
  let w (q : WaveVector) := (periodicDyadicOutputMultiplier J q).re
  refine ⟨J, ?_, ?_, ?_⟩
  · intro q
    exact ⟨Finset.sum_nonneg fun j _ => sq_nonneg _,
      (Complex.re_le_norm _).trans (norm_periodicDyadicOutputMultiplier_le_one J q)⟩
  · intro q hq hqlo hqhi
    have hD : q ∈ D := Finset.mem_filter.mpr ⟨mem_annularCutoffModes.mpr ⟨hq, hqhi⟩, hqlo⟩
    change (∑ j ∈ J, periodicDyadicBand j q ^ 2) = 1
    apply sum_sq_periodicDyadicBand_eq_one_of_cover J hq
    intro j hj
    obtain ⟨hjlo, hjhi⟩ := mem_periodicDyadicBandModes.mp hj
    exact Finset.mem_filter.mpr ⟨hK q hD j hj, by linarith, hjlo.le.trans hqhi⟩
  · intro q hq
    have hActive : ∃ j ∈ J, q ∈ periodicDyadicBandModes j := by
      by_contra! h
      apply hq
      change (∑ j ∈ J, periodicDyadicBand j q ^ 2) = 0
      exact Finset.sum_eq_zero fun j hj => by
        simp [periodicDyadicBand_eq_zero_of_notMem (h j hj)]
    obtain ⟨j, hj, hBand⟩ := hActive
    obtain ⟨hjlo, hjhi⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hFlo, hFhi⟩ := mem_periodicDyadicBandModes.mp hBand
    exact ⟨hjlo.trans hFlo, hFhi.trans_le (mul_le_mul_of_nonneg_left hjhi (by norm_num))⟩

noncomputable def retainedInputPairWeight (w : WaveVector → ℝ) (z : PeriodicSourceIndex) : ℝ :=
  w z.1.1 * w z.2.1

theorem retainedInputPairWeight_mem_Icc {w : WaveVector → ℝ}
    (hw : ∀ q, w q ∈ Icc (0 : ℝ) 1) (z : PeriodicSourceIndex) :
    retainedInputPairWeight w z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (hw _).1 (hw _).1,
    (mul_le_mul (hw _).2 (hw _).2 (hw _).1 zero_le_one).trans_eq (one_mul 1)⟩

/-- A nonzero retained pair has both inputs in the smooth gate's support.
    A first-input selector with floor at most M acts as the identity. -/
theorem retainedInputPairWeight_firstHigh_of_ne_zero {w : WaveVector → ℝ} {M R floor : ℝ}
    (hw : ∀ q, w q ≠ 0 → M < frequencyMagnitude q ∧ frequencyMagnitude q < 4 * R)
    (hfloor : floor ≤ M) {z : PeriodicSourceIndex} (hz : retainedInputPairWeight w z ≠ 0) :
    floor < frequencyMagnitude z.1.1 ∧
    (M < frequencyMagnitude z.1.1 ∧ frequencyMagnitude z.1.1 < 4 * R) ∧
    (M < frequencyMagnitude z.2.1 ∧ frequencyMagnitude z.2.1 < 4 * R) := by
  have h₀ : w z.1.1 ≠ 0 := fun h => hz (by simp [retainedInputPairWeight, h])
  have h₁ : w z.2.1 ≠ 0 := fun h => hz (by simp [retainedInputPairWeight, h])
  exact ⟨hfloor.trans_lt (hw _ h₀).1, hw _ h₀, hw _ h₁⟩

/-- Outside the low and high input tails, the smooth pair gate is one. -/
theorem retainedInputPairWeight_eq_one_of_notMem_tails
    {w : WaveVector → ℝ} {M R : ℝ} (hM : 0 < M)
    (hw : ∀ q, q ≠ 0 → 4 * M ≤ frequencyMagnitude q → frequencyMagnitude q ≤ R → w q = 1)
    {z : PeriodicSourceIndex} (hlo : z ∉ physicalSmallInputSet (4 * M))
    (hhi : z ∉ physicalLargeInputSet R) : retainedInputPairWeight w z = 1 := by
  have hmin : 4 * M < min (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1) := lt_of_not_ge hlo
  have hmax : max (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1) < R := lt_of_not_ge hhi
  have h₀ := hmin.trans_le (min_le_left (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1))
  have h₁ := hmin.trans_le (min_le_right (frequencyMagnitude z.1.1) (frequencyMagnitude z.2.1))
  have hne (q : WaveVector) (hq : 4 * M < frequencyMagnitude q) : q ≠ 0 := by
    intro h
    subst q
    simp [frequencyMagnitude] at hq
    linarith only [hM, hq]
  simp only [retainedInputPairWeight,
    hw _ (hne _ h₀) h₀.le ((le_max_left _ _).trans hmax.le),
    hw _ (hne _ h₁) h₁.le ((le_max_right _ _).trans hmax.le), one_mul]

#print axioms exists_periodicDyadicRetainedInputGate
#print axioms retainedInputPairWeight_eq_one_of_notMem_tails

end NavierStokes
