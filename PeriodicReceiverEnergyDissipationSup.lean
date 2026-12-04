import PeriodicReceiverFlexibleAmplitudeDissipation

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- Every retained mask has nonnegative energy on its Fourier section. -/
theorem PeriodicRetainedTransitionTest.maskEnergy_nonneg
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (t : ℝ) :
    0 ≤ test.maskEnergy u t := by
  unfold PeriodicRetainedTransitionTest.maskEnergy
  dsimp only
  apply Finset.sum_nonneg
  intro i _
  let F := periodicModeSynthesis E (fun n => velocityFourierCoeff (fun x => u (x, t)) n i)
  have hF₀ : UnitAddTorus.mFourierCoeff F 0 = 0 := by
    rw [show F = periodicModeSynthesis E (fun n => velocityFourierCoeff (fun x => u (x, t)) n i) from rfl,
      mFourierCoeff_periodicModeSynthesis, if_neg test.zeroNotMem]
  exact periodicAmbientAntiWick_quadratic_nonneg (fun k => periodicGaussianWindow (periodicDyadicScale k))
    periodicDyadicBandModes periodicDyadicBand (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) test.mask test.maskMeasurable test.maskBound test.maskNonneg
    ⟨F, (mem_periodicMeanZero _).mpr hF₀⟩

/-- A pointwise masked energy-dissipation bound gives the separate energy
    supremum and terminal dissipation bound from the finite-block estimate. -/
theorem PeriodicRetainedTransitionTest.sup_energy_add_dissipation_le
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L ν r q bound : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (hν : 0 ≤ ν) (hrq : r ≤ q)
    (hbound : ∀ t ∈ Icc r q, test.maskEnergy u t + ν * test.maskDissipation u r t ≤ bound) :
    sSup ((test.maskEnergy u) '' Icc r q) + ν * test.maskDissipation u r q ≤ 2 * bound := by
  have hsup : sSup ((test.maskEnergy u) '' Icc r q) ≤ bound := by
    apply csSup_le
    · exact ⟨test.maskEnergy u r, r, left_mem_Icc.mpr hrq, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (le_add_of_nonneg_right (mul_nonneg hν (test.maskDissipation_nonneg u ht.1))).trans (hbound t ht)
  have hdiss : ν * test.maskDissipation u r q ≤ bound :=
    (le_add_of_nonneg_left (test.maskEnergy_nonneg u q)).trans (hbound q (right_mem_Icc.mpr hrq))
  linarith

end NavierStokes
