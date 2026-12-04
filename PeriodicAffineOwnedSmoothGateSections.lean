import PeriodicAffineSmoothInputGate
import PeriodicAffineRetainedNearWorkBound
import PeriodicDiscreteWeightedConvectionSupport

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

private theorem zero_periodicDyadicOutputMultiplier_of_subset
    {J K : Finset ℤ} (h : J ⊆ K) {n : WaveVector} (hK : periodicDyadicOutputMultiplier K n = 0) :
    periodicDyadicOutputMultiplier J n = 0 := by
  have hK₀ : ∑ j ∈ K, periodicDyadicBand j n ^ 2 = 0 := by
    simpa only [periodicDyadicOutputMultiplier, Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re hK
  have hJ₀ : ∑ j ∈ J, periodicDyadicBand j n ^ 2 = 0 := le_antisymm
    ((Finset.sum_le_sum_of_subset_of_nonneg h (fun j _ _ => sq_nonneg (periodicDyadicBand j n))).trans_eq hK₀)
    (Finset.sum_nonneg fun j _ => sq_nonneg (periodicDyadicBand j n))
  simp [periodicDyadicOutputMultiplier, hJ₀]

/-- The padded section also fixes the physical frequency window of the
    actual smooth high receiver before its analysis labels are selected. -/
theorem exists_owned_smoothOutput_paddedSections_and_active_window {M R P : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ (cover : Finset ℤ) (E : Finset WaveVector),
      let D := affineRetainedInputModes M (4 * R)
      let low := cover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
      let wHigh := periodicDyadicOutputMultiplier (cover \ low)
      (∀ n, wHigh n ≠ 0 → P / 4 < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 32 * R) ∧
      (0 : WaveVector) ∉ E ∧ D ⊆ E ∧
      (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E ∧ periodicDyadicOutputMultiplier cover (n + m) = 1) ∧
      (∀ n ∉ E, wHigh n = 0) ∧
      (∀ (w : WaveVector → ℂ), (∀ n, w n ≠ 0 → n ∈ D) → ∀ J : Finset GridPhase,
        ∀ z ∈ periodicConvectionActiveGridLabels w J, 0 < z.1 ∧ periodicDyadicBandModes z.1 ⊆ E) ∧
      (∀ J : Finset GridPhase, ∀ z ∈ periodicConvectionActiveGridLabels wHigh J,
        0 < z.1 ∧ periodicDyadicBandModes z.1 ⊆ E ∧ P / 16 < periodicDyadicScale z.1 ∧
          periodicDyadicScale z.1 < 32 * R) := by
  classical
  let D := affineRetainedInputModes M (4 * R)
  let F := affineRetainedConvectionModes M (4 * R)
  have hDF : D ⊆ F := affineRetainedInputModes_subset_convectionModes _ _
  have hF (q : WaveVector) (hq : q ∈ F) : frequencyMagnitude q ≤ 8 * R := by
    have h := frequencyMagnitude_le_of_mem_affineRetainedConvectionModes (show 0 ≤ 4 * R by positivity) hq
    linarith only [h]
  obtain ⟨cover, F₁, hF₁₀, hFF₁, hCover, hF₁, hCoverOff⟩ :=
    exists_padded_periodicDyadicOutput_cover (show 0 ≤ 8 * R by positivity) F
      (zero_notMem_affineRetainedConvectionModes hM) hF
  let low := cover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
  let wHigh := periodicDyadicOutputMultiplier (cover \ low)
  obtain ⟨_, _, _, _, hHighFloor⟩ := periodicDyadicOutputMultiplier_split_collar cover P
  have hHighF (n : WaveVector) (hn : wHigh n ≠ 0) : n ∈ F₁ := by
    by_contra h
    exact hn (zero_periodicDyadicOutputMultiplier_of_subset Finset.sdiff_subset (hCoverOff n h))
  have hWindow (n : WaveVector) (hn : wHigh n ≠ 0) : P / 4 < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 32 * R :=
    ⟨lt_of_not_ge fun h => hn (hHighFloor n h), (hF₁ n (hHighF n hn)).trans_eq (by ring)⟩
  obtain ⟨E, hE₀, hF₁E, hActive⟩ := exists_periodicConvectionPaddedSection F₁ hF₁₀
  refine ⟨cover, E, hWindow, hE₀, hDF.trans (hFF₁.trans hF₁E), ?_, ?_, ?_, ?_⟩
  · intro n hn m hm hne
    have hsum : n + m ∈ F := add_mem_affineRetainedConvectionModes hn hm hne
    refine ⟨hF₁E (hFF₁ hsum), ?_⟩
    unfold periodicDyadicOutputMultiplier
    rw [sum_sq_periodicDyadicBand_eq_one_of_cover cover hne (fun j hj => hCover (n + m) hsum j hj)]
    simp
  · intro n hn
    exact not_ne_iff.mp fun h => hn (hF₁E (hHighF n h))
  · intro w hw
    exact hActive w fun n hn => hFF₁ (hDF (hw n hn))
  · intro J z hz
    obtain ⟨hpos, hBand⟩ := hActive wHigh hHighF J z hz
    obtain ⟨h₁, h₂⟩ := periodicConvectionActiveGridLabels_scale hWindow hz
    exact ⟨hpos, hBand, by linarith only [h₁], h₂⟩

/-- One padded Fourier section contains the retained inputs, their sums,
    and every analysis band meeting the smooth high receiver. Its active
    output scales are between P/16 and 32R. -/
theorem exists_owned_smoothOutput_paddedSections {M R P : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ (cover : Finset ℤ) (E : Finset WaveVector),
      let D := affineRetainedInputModes M (4 * R)
      let low := cover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
      let wHigh := periodicDyadicOutputMultiplier (cover \ low)
      (0 : WaveVector) ∉ E ∧ D ⊆ E ∧
      (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E ∧ periodicDyadicOutputMultiplier cover (n + m) = 1) ∧
      (∀ n ∉ E, wHigh n = 0) ∧
      (∀ (w : WaveVector → ℂ), (∀ n, w n ≠ 0 → n ∈ D) → ∀ J : Finset GridPhase,
        ∀ z ∈ periodicConvectionActiveGridLabels w J, 0 < z.1 ∧ periodicDyadicBandModes z.1 ⊆ E) ∧
      (∀ J : Finset GridPhase, ∀ z ∈ periodicConvectionActiveGridLabels wHigh J,
        0 < z.1 ∧ periodicDyadicBandModes z.1 ⊆ E ∧ P / 16 < periodicDyadicScale z.1 ∧
          periodicDyadicScale z.1 < 32 * R) := by
  obtain ⟨cover, E, h⟩ := exists_owned_smoothOutput_paddedSections_and_active_window (P := P) hM hR
  exact ⟨cover, E, h.2⟩

end NavierStokes
