import PeriodicAffineHighReceiverWork

namespace NavierStokes

/-- An output multiplier can be used for receiver localization whenever
    it is one at the sum frequencies of the two actual input sections. -/
theorem periodicRawConvectionWork_smul_receiver_eq_of_sum_modes
    (E N K : Finset WaveVector) (a b v : WaveVector → ComplexVelocity)
    (hb : ∀ m ∉ K, b m = 0) (w : WaveVector → ℂ)
    (hw : ∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → w (n + m) = 1) :
    periodicRawConvectionWork E N a b (fun q => w q • v q) =
      periodicRawConvectionWork E N a b v := by
  classical
  unfold periodicRawConvectionWork
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun n hn => ?_
  by_cases hq : q = 0
  · subst q
    simp
  by_cases hm : q - n ∈ K
  · have heq : n + (q - n) = q := by abel
    have h := hw n hn (q - n) hm (fun hz => hq (heq ▸ hz))
    rw [heq] at h
    simp only [h, one_smul]
  · simp [hb (q - n) hm]

/-- The smooth dyadic output multiplier is one when its bands cover the
    given nonzero mode. -/
theorem sum_sq_periodicDyadicBand_eq_one_of_cover
    (J : Finset ℤ) {q : WaveVector} (hq : q ≠ 0)
    (hJ : ∀ j, q ∈ periodicDyadicBandModes j → j ∈ J) :
    (∑ j ∈ J, periodicDyadicBand j q ^ 2) = 1 := by
  have hzero (j : ℤ) (hj : j ∉ J) :
      periodicBandWeight (periodicDyadicBandModes j) (periodicDyadicBand j) q = 0 := by
    rw [periodicBandWeight_periodicDyadicBand_eq,
      periodicDyadicBand_eq_zero_of_notMem (fun h => hj (hJ j h))]
    simp
  apply (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun j _ => sq_nonneg _) zero_le_one).mp
  calc
    _ = ∑ j ∈ J, periodicBandWeight (periodicDyadicBandModes j) (periodicDyadicBand j) q := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun j _ => (periodicBandWeight_periodicDyadicBand_eq j q).symm
    _ = ∑' j, periodicBandWeight (periodicDyadicBandModes j) (periodicDyadicBand j) q :=
      (tsum_eq_sum hzero).symm
    _ = _ := by rw [tsum_periodicDyadicBandWeight_eq_one hq, ENNReal.ofReal_one]

/-- The exact signed work is preserved by the smooth sum of every
    dyadic output band incident to its nonzero sum frequencies. -/
theorem periodicRawConvectionWork_dyadicOutputMultiplier_eq
    (E N K : Finset WaveVector) (a b v : WaveVector → ComplexVelocity)
    (hb : ∀ m ∉ K, b m = 0) (J : Finset ℤ)
    (hJ : ∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → ∀ j, n + m ∈ periodicDyadicBandModes j → j ∈ J) :
    periodicRawConvectionWork E N a b
        (fun q => (↑(∑ j ∈ J, periodicDyadicBand j q ^ 2) : ℂ) • v q) =
      periodicRawConvectionWork E N a b v := by
  apply periodicRawConvectionWork_smul_receiver_eq_of_sum_modes E N K a b v hb
  intro n hn m hm hnm
  rw [sum_sq_periodicDyadicBand_eq_one_of_cover J hnm (hJ n hn m hm hnm), Complex.ofReal_one]

end NavierStokes
