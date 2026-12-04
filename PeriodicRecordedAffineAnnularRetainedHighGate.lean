import PeriodicRecordedAffineAnnularHighGate
import PeriodicAffineCollarWitnessedSaturation

open Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- Only sums of two retained inputs enter the sampled high work. An annulus
    containing their high outputs and low shifts therefore needs the buffer
    up to `8 * R + Mchart`. -/
theorem retainedSmoothHigh_pair_mem_annulus_and_lowShifts
    {n m : WaveVector} {P R ρ U Mchart : ℝ} (hM : 0 ≤ Mchart)
    (hn : frequencyMagnitude n < 4 * R) (hm : frequencyMagnitude m < 4 * R)
    (hHigh : P / 4 < frequencyMagnitude (n + m))
    (hlo : ρ + Mchart ≤ P / 4) (hhi : 8 * R + Mchart ≤ U)
    (O : Finset WaveVector) (hO : ∀ q, ρ ≤ frequencyMagnitude q → frequencyMagnitude q ≤ U → q ∈ O) :
    n + m ∈ O ∧ ∀ l ∈ annularCutoffModes Mchart, n + m - l ∈ O := by
  have hUpper : frequencyMagnitude (n + m) < 8 * R :=
    (frequencyMagnitude_add_le n m).trans_lt (by linarith only [hn, hm])
  refine ⟨hO _ (by linarith only [hHigh, hlo, hM]) (by linarith only [hUpper, hhi, hM]), ?_⟩
  intro l hl
  have hFreq := (mem_annularCutoffModes.mp hl).2
  have hLow : frequencyMagnitude (n + m) ≤ frequencyMagnitude (n + m - l) + frequencyMagnitude l := by
    simpa only [sub_add_cancel] using frequencyMagnitude_add_le (n + m - l) l
  have hUp := frequencyMagnitude_sub_le (n + m) l
  exact hO _ (by linarith only [hHigh, hFreq, hLow, hlo]) (by linarith only [hUpper, hFreq, hUp, hhi])

/-- The low commutator vanishes on a retained high interaction when its
    output and low shifts lie in the same preassigned section. -/
theorem periodicTerminalAnnularLowCommutatorModes_eq_zero_on_retainedSmoothHigh_pair
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) {n m : WaveVector} {P R ρ U Mchart : ℝ}
    (hM : 0 ≤ Mchart) (hn : frequencyMagnitude n < 4 * R) (hm : frequencyMagnitude m < 4 * R)
    (hHigh : P / 4 < frequencyMagnitude (n + m))
    (hlo : ρ + Mchart ≤ P / 4) (hhi : 8 * R + Mchart ≤ U)
    (O : Finset WaveVector) (hO : ∀ q, ρ ≤ frequencyMagnitude q → frequencyMagnitude q ≤ U → q ∈ O) :
    periodicTerminalAnnularLowCommutatorModes O (velocityFourierCoeff (periodicLowFrequencyVelocity Mchart w))
      (velocityFourierCoeff w) (n + m) = 0 := by
  obtain ⟨hOut, hShift⟩ := retainedSmoothHigh_pair_mem_annulus_and_lowShifts hM hn hm hHigh hlo hhi O hO
  apply periodicTerminalAnnularLowCommutatorModes_eq_zero_of_same_side O (annularCutoffModes Mchart)
  · intro l hl
    rw [velocityFourierCoeff_periodicLowFrequencyVelocity hw, if_neg hl]
  · exact fun l hl => iff_of_true (hShift l hl) hOut

/-- The annular buffer admits every nonzero retained output used by the
    same smooth high multiplier. -/
theorem annular_mem_of_retained_smoothHigh_output
    {M Mchart P R ρ U : ℝ} (hM : 0 ≤ M) (hChart : 0 ≤ Mchart)
    (hlo : ρ + Mchart ≤ P / 4) (hhi : 8 * R + Mchart ≤ U)
    (O : Finset WaveVector) (hO : ∀ q, ρ ≤ frequencyMagnitude q → frequencyMagnitude q ≤ U → q ∈ O)
    (cover : Finset ℤ) :
    let D := affineRetainedInputModes M (4 * R)
    let Jhigh := cover \ cover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
    ∀ n ∈ D, ∀ m ∈ D, periodicDyadicOutputMultiplier Jhigh (n + m) ≠ 0 → n + m ∈ O := by
  intro D Jhigh n hn m hm hHigh
  have hLow : P / 4 < frequencyMagnitude (n + m) := by
    apply lt_of_not_ge
    exact fun h => hHigh ((periodicDyadicOutputMultiplier_split_collar cover P).2.2.2.2 (n + m) h)
  exact (retainedSmoothHigh_pair_mem_annulus_and_lowShifts hChart
    ((mem_affineRetainedInputModes hM).mp hn).2 ((mem_affineRetainedInputModes hM).mp hm).2 hLow hlo hhi O hO).1

/-- Fix a Fourier section for the retained inputs, smooth output cover and
    the original annulus before choosing sample labels. -/
theorem exists_annular_retained_smoothHigh_sections
    {M Mchart P R ρ U : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hChart : 0 ≤ Mchart)
    (hlo : ρ + Mchart ≤ P / 4) (hhi : 8 * R + Mchart ≤ U)
    (O : Finset WaveVector) (hO₀ : (0 : WaveVector) ∉ O)
    (hO : ∀ q, ρ ≤ frequencyMagnitude q → frequencyMagnitude q ≤ U → q ∈ O) :
    ∃ cover E,
      let D := affineRetainedInputModes M (4 * R)
      let Jhigh := cover \ cover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
      O ⊆ E ∧ (0 : WaveVector) ∉ E ∧ D ⊆ E ∧
      (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E ∧ periodicDyadicOutputMultiplier cover (n + m) = 1) ∧
      ∀ n ∈ D, ∀ m ∈ D, periodicDyadicOutputMultiplier Jhigh (n + m) ≠ 0 → n + m ∈ O := by
  obtain ⟨cover, E₀, _, hE₀, hD, hSum, _⟩ :=
    exists_owned_smoothOutput_paddedSections_and_active_window (P := P) hM hR
  refine ⟨cover, E₀ ∪ O, Finset.subset_union_right, ?_, hD.trans Finset.subset_union_left, ?_,
    annular_mem_of_retained_smoothHigh_output hM hChart hlo hhi O hO cover⟩
  · exact fun h => (Finset.mem_union.mp h).elim hE₀ hO₀
  · intro n hn m hm hnm
    obtain ⟨hmem, heq⟩ := hSum n hn m hm hnm
    exact ⟨Finset.mem_union_left _ hmem, heq⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- Projecting the actual sampled high receiver onto the preassigned
    annulus preserves its work whenever the annulus contains the effective
    high-output sums. Padding modes outside these sums do not enter the identity. -/
theorem AffineSampledCollarChart.highWork_eq_annularOutput_of_buffer
    (d : AffineSampledCollarChart) (E : AffineSampledCollarSection) (u : Velocity) (χ : Space → ℝ)
    (scale t : ℝ) {M P R ρ U : ℝ} (hM : 0 ≤ M) (hD : affineRetainedInputModes M (4 * R) ⊆ E.modes)
    (hIn : ∀ n, periodicDyadicOutputMultiplier E.inputBands n ≠ 0 →
      M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R)
    (cover : Finset ℤ) (hHigh : E.outputBands = cover \ cover.filter (fun j => 4 * periodicDyadicScale j ≤ P))
    (hlo : ρ ≤ P / 4) (hhi : 8 * R ≤ U)
    (O : Finset WaveVector) (hO : ∀ q, ρ ≤ frequencyMagnitude q → frequencyMagnitude q ≤ U → q ∈ O) :
    let θ (y : Space) := χ y • complexPacketRealVelocity (d.receiver (chart.symm y, t))
    let c (n : WaveVector) := periodicDyadicOutputMultiplier E.inputBands n • velocityFourierCoeff
      (fun x => u (x, d.clock scale t)) n
    let out := affineHighOutputReceiver scale (d.frame t) (d.center t) θ
    d.highWork E u χ scale t =
      (periodicConvectionWork E.modes c c (fun q => if q ∈ O then
        periodicDyadicOutputMultiplier E.outputBands q • lerayMode q (out q) else 0)).re := by
  classical
  intro θ c out
  let w (q : WaveVector) := periodicDyadicOutputMultiplier E.outputBands q
  let v (q : WaveVector) := w q • lerayMode q (out q)
  let vO (q : WaveVector) := if q ∈ O then v q else 0
  have hFirst (n : WaveVector) (hn : n ∉ E.modes) : c n = 0 := by
    have hw : periodicDyadicOutputMultiplier E.inputBands n = 0 := by
      by_contra hw
      exact hn (hD ((mem_affineRetainedInputModes hM).mpr (hIn n hw)))
    simp [c, hw]
  have hv (q : WaveVector) : waveDot q (v q) = 0 := by simp [v, waveDot_smul]
  have hvO (q : WaveVector) : waveDot q (vO q) = 0 := by
    by_cases hq : q ∈ O
    · simpa only [vO, if_pos hq] using hv q
    · simp [vO, hq, waveDot]
  change (periodicConvectionWork E.modes c c v).re = (periodicConvectionWork E.modes c c vO).re
  apply congrArg Complex.re
  unfold periodicConvectionWork
  rw [inner_periodicModeSynthesis_projectedConvection_eq_sum E.modes E.modes c c v hFirst (fun q _ => hv q),
    inner_periodicModeSynthesis_projectedConvection_eq_sum E.modes E.modes c c vO hFirst (fun q _ => hvO q)]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun n _ => ?_
  by_cases hq : q ∈ O
  · simp [vO, hq]
  have hZero : w q = 0 ∨ c n = 0 ∨ c (q - n) = 0 := by
    by_contra! h
    have hLow : P / 4 < frequencyMagnitude q := by
      apply lt_of_not_ge
      intro hq'
      exact h.1 (by simpa only [w, hHigh] using
        (periodicDyadicOutputMultiplier_split_collar cover P).2.2.2.2 q hq')
    have hobtain (k : WaveVector) (hk : c k ≠ 0) : frequencyMagnitude k < 4 * R := by
      apply (hIn k ?_).2
      intro hzero
      exact hk (by simp [c, hzero])
    have hFreq : frequencyMagnitude q < 8 * R := by
      have hTriangle := frequencyMagnitude_add_le (q - n) n
      rw [sub_add_cancel] at hTriangle
      linarith only [hTriangle, hobtain n h.2.1, hobtain (q - n) h.2.2]
    exact hq (hO q (hlo.trans hLow.le) (hFreq.le.trans hhi))
  rcases hZero with hz | hz | hz <;> simp [vO, v, hq, hz, waveDot]

end NavierStokes
