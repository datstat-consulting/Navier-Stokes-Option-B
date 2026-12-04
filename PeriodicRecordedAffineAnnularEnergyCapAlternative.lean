import PeriodicRecordedAffineAnnularProjectedCap
import PeriodicCoreStopping

open MeasureTheory Set

namespace NavierStokes

/-- For a symmetric section, the preprojected physical cell energy is the
    sum of precisely the velocity modes used by its annular stopping test. -/
theorem cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (corner : Space) (O : Finset WaveVector)
    (hO : ∀ k, -k ∈ O ↔ k ∈ O) :
    cellEnergy corner (periodicTerminalAnnularVelocity O w) = ∑ k ∈ O, velocityModeEnergy w k := by
  classical
  have hsum := velocityModeEnergy_hasSum (smooth_periodicTerminalAnnularVelocity O w).continuous
    (periodic_periodicTerminalAnnularVelocity O w) corner
  have hEq (k : WaveVector) : velocityModeEnergy (periodicTerminalAnnularVelocity O w) k =
      if k ∈ O then velocityModeEnergy w k else 0 := by
    unfold velocityModeEnergy
    rw [velocityFourierCoeff_periodicTerminalAnnularVelocity hw O hO k]
    split_ifs <;> simp
  rw [← hsum.tsum_eq, tsum_eq_sum (s := O) (fun k hk => by simp only [hEq, if_neg hk])]
  exact Finset.sum_congr rfl fun k hk => by simp only [hEq, if_pos hk]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5800000 in
/-- On the selected collar's original interval, either its complete
    preprojected annulus satisfies the normalized energy cap, or a
    comparable dyadic section pays on an interval inside that prefix. -/
theorem SolvesOn.exists_annular_energyCap_or_comparable_paid_interval
    {T ν reset lo hi δ B : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hreset : reset ∈ Ico 0 T) (hlo : 0 < lo) (hhi : lo ≤ hi) (hδ : 0 < δ)
    (hBudget : 128 * hi * δ ^ 2 ≤ 16 * lo ^ 2 * B ^ 2) (base : Space) :
    ∃ M ≥ (1 : ℝ), ∀ {scale q : ℝ}, M ≤ lo * scale → reset ≤ q → q < T →
      ∀ O : Finset WaveVector, (∀ k ∈ O, 4 * (lo * scale) ≤ frequencyMagnitude k ∧
        frequencyMagnitude k ≤ 4 * (hi * scale)) →
      (∀ t ∈ Icc reset q, scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, t)) k ≤ B ^ 2) ∨
        ∃ j : ℤ, ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
          reset < w.left ∧ w.right ≤ q ∧ lo * scale ≤ w.scale ∧ w.scale ≤ 4 * (hi * scale) ∧
          w.scale = periodicDyadicScale j ∧
          δ ^ 2 = w.scale * ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, w.right)) k := by
  obtain ⟨M, hM, hSmall⟩ := hu.exists_small_band_reset hreset (sq_pos_of_pos hδ)
  refine ⟨M, hM, ?_⟩
  intro scale q hLarge hRq hq O hO
  have hLower : 1 ≤ lo * scale := hM.trans hLarge
  have hScale : 0 < scale := pos_of_mul_pos_right (zero_lt_one.trans_le hLower) hlo.le
  by_cases hCap : ∀ t ∈ Icc reset q, scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, t)) k ≤ B ^ 2
  · exact Or.inl hCap
  push_neg at hCap
  obtain ⟨t, ht, hEnergy⟩ := hCap
  let v (x : Space) := u (x, t)
  have hGradient : 2 * (4 * (hi * scale)) * (16 * δ ^ 2) <
      ∑ k ∈ O, frequencyMagnitude k ^ 2 * velocityModeEnergy v k := by
    calc
      _ = (128 * hi * δ ^ 2) * scale := by ring
      _ ≤ (16 * lo ^ 2 * B ^ 2) * scale := mul_le_mul_of_nonneg_right hBudget hScale.le
      _ = (16 * lo ^ 2 * scale) * B ^ 2 := by ring
      _ < (16 * lo ^ 2 * scale) * (scale * ∑ k ∈ O, velocityModeEnergy v k) :=
        mul_lt_mul_of_pos_left hEnergy (by positivity)
      _ = (4 * (lo * scale)) ^ 2 * ∑ k ∈ O, velocityModeEnergy v k := by ring
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (hO k hk).1 2) (velocityModeEnergy_nonneg v k)
  have hRange : 4 * (lo * scale) ≤ 4 * (hi * scale) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhi hScale.le) (by norm_num)
  obtain ⟨j, hjLower, hjUpper, hjHit⟩ := exists_dyadicBand_energy_of_gradient hLower hRange O hO hGradient
  have hJone : 1 ≤ periodicDyadicScale j := hLower.trans hjLower
  have hJsmall := (hSmall (periodicDyadicScale j) (periodicDyadicBandModes j) (hLarge.trans hjLower)
    (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le)).trans_le
      (div_le_self (sq_nonneg δ) hJone)
  obtain ⟨w, hwLeft, hwRight, hwScale, hwHit⟩ := hu.exists_paid_annular_core_interval_of_small_reset
    hmean hν (periodicDyadicScale_pos j) hδ hreset.1 ht.1 (ht.2.trans_lt hq) (periodicDyadicBandModes j)
    (periodicDyadicBandModes_zero_notMem j) (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le)
    (fun k hk => (mem_periodicDyadicBandModes.mp hk).2.le) base hJsmall hjHit
  exact Or.inr ⟨j, w, hwLeft, hwRight.trans ht.2, hjLower.trans_eq hwScale.symm, hwScale.trans_le hjUpper,
    hwScale, by simpa only [hwScale] using hwHit⟩

#print axioms cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy
#print axioms SolvesOn.exists_annular_energyCap_or_comparable_paid_interval

end NavierStokes
