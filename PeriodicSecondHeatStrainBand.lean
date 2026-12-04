import PeriodicSecondHeatAugmentedFloorQueue

open MeasureTheory Set

namespace NavierStokes

/-- A strain crossing of a finite low-pass field contains a nonzero mode
    above the exact second-heat cutoff when the lower field is small. -/
theorem LowFrequencyTaylorBounds.secondHeat_strain_has_above_cutoff_mode
    {u : Velocity} {T scale radius ε c t upper : ℝ}
    (hTaylor : LowFrequencyTaylorBounds u T (4 * RecurrentBlockBandExit.heatInputFloor scale)
      scale radius ε)
    (hscale : 1 ≤ scale) (hc : 0 < c) (hε : ε ≤ c / 2) (ht : t ∈ Ico 0 T)
    (hupper : 4 * RecurrentBlockBandExit.heatInputFloor scale ≤ upper)
    (hupper₀ : 0 ≤ upper) (x : Space)
    (hstrain : c * scale ^ 2 ≤
      ‖fderiv ℝ (periodicLowFrequencyVelocity upper (fun y => u (y, t))) x‖) :
    let modes := annularCutoffModes upper \
      annularCutoffModes (4 * RecurrentBlockBandExit.heatInputFloor scale)
    c / 2 * scale ^ 2 ≤ 3 * upper * ∑ k ∈ modes, ‖velocityFourierCoeff (fun y => u (y, t)) k‖ ∧
      ∃ k ∈ modes, 4 * RecurrentBlockBandExit.heatInputFloor scale ≤ frequencyMagnitude k ∧
        frequencyMagnitude k ≤ upper ∧ 0 < ‖velocityFourierCoeff (fun y => u (y, t)) k‖ := by
  classical
  intro modes
  let w (y : Space) := u (y, t)
  let A := fderiv ℝ (periodicLowFrequencyVelocity upper w) x
  let B := fderiv ℝ (periodicLowFrequencyVelocity (4 * RecurrentBlockBandExit.heatInputFloor scale) w) x
  have hlow : ‖B‖ ≤ ε * scale ^ 2 := (hTaylor t ht x).2.1
  have hdiff : c / 2 * scale ^ 2 ≤ ‖A - B‖ := by
    have htriangle := norm_add_le (A - B) B
    rw [sub_add_cancel] at htriangle
    change c * scale ^ 2 ≤ ‖A‖ at hstrain
    have hbudget := mul_le_mul_of_nonneg_right hε (sq_nonneg scale)
    linarith
  have hsum : ‖A - B‖ ≤ 3 * upper * ∑ k ∈ modes, ‖velocityFourierCoeff w k‖ :=
    norm_fderiv_periodicLowFrequencyVelocity_cutoff_sub_le hupper hupper₀ w x
  have hmass := hdiff.trans hsum
  have hpos : 0 < c / 2 * scale ^ 2 := by positivity
  have hcoeff : ∃ k ∈ modes, 0 < ‖velocityFourierCoeff w k‖ := by
    by_contra h
    have hz : ∀ k ∈ modes, ‖velocityFourierCoeff w k‖ = 0 := by
      intro k hk
      have hn : ¬ 0 < ‖velocityFourierCoeff w k‖ := fun hp => h ⟨k, hk, hp⟩
      exact le_antisymm (le_of_not_gt hn) (norm_nonneg _)
    have hs : ∑ k ∈ modes, ‖velocityFourierCoeff w k‖ = 0 := Finset.sum_eq_zero hz
    rw [hs, mul_zero] at hmass
    linarith
  obtain ⟨k, hk, hnonzero⟩ := hcoeff
  have hk' := Finset.mem_sdiff.mp hk
  obtain ⟨hne, hfreq⟩ := mem_annularCutoffModes.mp hk'.1
  have hlower : 4 * RecurrentBlockBandExit.heatInputFloor scale ≤ frequencyMagnitude k := by
    by_contra h
    exact hk'.2 (mem_annularCutoffModes.mpr ⟨hne, (le_of_lt (lt_of_not_ge h))⟩)
  exact ⟨hmass, k, hk, hlower, hfreq, hnonzero⟩

end NavierStokes
