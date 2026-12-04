import PeriodicAffineHighVelocityFourier

open MeasureTheory Set

namespace NavierStokes

/-- With zero mean, the physical high-velocity series is supported on
    frequencies strictly above the low cutoff. -/
theorem complex_periodicHighFrequencyVelocity_eq_threshold_tsum
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u) (hmean : velocityFourierCoeff u 0 = 0)
    (M : ℝ) (x : Space) (j : Fin 3) :
    ((u x j - periodicLowFrequencyVelocity M u x j : ℝ) : ℂ) =
      ∑' n : WaveVector, ({n : WaveVector | M < frequencyMagnitude n}.indicator
        (fun n => velocityFourierCoeff u n j * modeCharacter n x)) n := by
  classical
  let U : Set WaveVector := {n | n ∉ annularCutoffModes M}
  let S : Set WaveVector := {n | M < frequencyMagnitude n}
  let f (n : WaveVector) := velocityFourierCoeff u n j * modeCharacter n x
  have hzero : f 0 = 0 := by simp [f, hmean]
  have hpoint (n : WaveVector) : U.indicator f n = S.indicator f n := by
    by_cases h0 : n = 0
    · subst n
      by_cases hu0 : (0 : WaveVector) ∈ U <;> by_cases hs0 : (0 : WaveVector) ∈ S <;>
        simp [hu0, hs0, hzero]
    · by_cases hn : frequencyMagnitude n ≤ M
      · have hU : n ∉ U := by simp [U, mem_annularCutoffModes, h0, hn]
        have hS : n ∉ S := by simpa [S] using not_lt_of_ge hn
        simp [hU, hS]
      · have hU : n ∈ U := by
          change n ∉ annularCutoffModes M
          intro hmem
          exact hn (mem_annularCutoffModes.mp hmem).2
        have hS : n ∈ S := lt_of_not_ge hn
        simp [hU, hS]
  calc
    _ = ∑' n : {n : WaveVector // n ∉ annularCutoffModes M}, f n.1 :=
      complex_periodicHighFrequencyVelocity_eq_tsum hu M x j
    _ = ∑' n : WaveVector, U.indicator f n := tsum_subtype U f
    _ = ∑' n : WaveVector, S.indicator f n := tsum_congr hpoint
    _ = _ := rfl

end NavierStokes
