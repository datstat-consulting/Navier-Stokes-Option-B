import PeriodicRecordedAffineAnnularConvection

namespace NavierStokes

/-- The Fourier multiplier of the commutator of a cutoff section with
    transport by a prescribed low velocity. -/
noncomputable def periodicTerminalAnnularLowCommutatorModes
    (O : Finset WaveVector) (a c : WaveVector → ComplexVelocity) (k : WaveVector) : ComplexVelocity :=
  fullConvection a (fun n => if n ∈ O then c n else 0) k - (if k ∈ O then fullConvection a c k else 0)

/-- A mode whose entire low interaction neighborhood is on one side of the
    section boundary has zero commutator coefficient. -/
theorem periodicTerminalAnnularLowCommutatorModes_eq_zero_of_same_side
    (O E : Finset WaveVector) (a c : WaveVector → ComplexVelocity) (k : WaveVector)
    (ha : ∀ l ∉ E, a l = 0) (hside : ∀ l ∈ E, k - l ∈ O ↔ k ∈ O) :
    periodicTerminalAnnularLowCommutatorModes O a c k = 0 := by
  classical
  unfold periodicTerminalAnnularLowCommutatorModes
  by_cases hk : k ∈ O
  · rw [if_pos hk, sub_eq_zero]
    unfold fullConvection
    congr 1
    apply tsum_congr
    intro l
    by_cases hl : l ∈ E
    · simp only [convectionSummand, if_pos ((hside l hl).mpr hk)]
    · simp [convectionSummand, ha l hl]
  · rw [if_neg hk, sub_zero]
    unfold fullConvection
    have hz : (fun l => convectionSummand k a (fun n => if n ∈ O then c n else 0) l) = fun _ => 0 := by
      funext l
      by_cases hl : l ∈ E
      · have hm : k - l ∉ O := fun h => hk ((hside l hl).mp h)
        simp [convectionSummand, hm]
      · simp [convectionSummand, ha l hl]
    rw [hz, tsum_zero, smul_zero]

/-- On the buffered interior of a physical annulus, the registered low
    cutoff cannot move an input across a projection boundary. -/
theorem periodicTerminalAnnularLowCommutatorModes_eq_zero_on_buffered_annulus
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector)
    {M ρ R : ℝ} (hM : 0 ≤ M)
    (hO : ∀ n, n ∈ O ↔ ρ ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ R)
    (k : WaveVector) (hlo : ρ + M ≤ frequencyMagnitude k) (hhi : frequencyMagnitude k + M ≤ R) :
    periodicTerminalAnnularLowCommutatorModes O (velocityFourierCoeff (periodicLowFrequencyVelocity M w))
      (velocityFourierCoeff w) k = 0 := by
  apply periodicTerminalAnnularLowCommutatorModes_eq_zero_of_same_side O (annularCutoffModes M)
  · intro l hl
    rw [velocityFourierCoeff_periodicLowFrequencyVelocity hw, if_neg hl]
  · intro l hl
    have hlM := (mem_annularCutoffModes.mp hl).2
    have hk : k ∈ O := (hO k).mpr ⟨by linarith only [hlo, hM], by linarith only [hhi, hM]⟩
    have hnLo : frequencyMagnitude k ≤ frequencyMagnitude (k - l) + frequencyMagnitude l := by
      simpa only [sub_add_cancel] using frequencyMagnitude_add_le (k - l) l
    have hnHi := frequencyMagnitude_sub_le k l
    have hn : k - l ∈ O := (hO (k - l)).mpr
      ⟨by linarith only [hnLo, hlM, hlo], by linarith only [hnHi, hlM, hhi]⟩
    exact iff_of_true hn hk

end NavierStokes
