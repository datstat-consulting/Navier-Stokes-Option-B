import PeriodicAffineSmoothInputPressureBound

open Set
open scoped Classical

namespace NavierStokes

/-- Both actual gated inputs lie below 4R, so their sum lies below 8R. -/
theorem frequencyMagnitude_add_lt_of_smoothInputModes
    {M R : ℝ} (hM : 0 ≤ M) {n m : WaveVector}
    (hn : n ∈ affineRetainedInputModes M (4 * R)) (hm : m ∈ affineRetainedInputModes M (4 * R)) :
    frequencyMagnitude (n + m) < 8 * R := by
  have hn' := ((mem_affineRetainedInputModes hM).mp hn).2
  have hm' := ((mem_affineRetainedInputModes hM).mp hm).2
  exact (frequencyMagnitude_add_le n m).trans_lt
    ((add_lt_add hn' hm').trans_eq (by ring))

/-- The signed projected convection work of the smooth input signals
    only samples the receiver through its 8R output cutoff. -/
theorem periodicConvectionWork_smoothInputs_eq_outputCut
    (E : Finset WaveVector) {M R : ℝ} (w : WaveVector → ℝ)
    (hw : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R)
    (a b v : WaveVector → ComplexVelocity) :
    let p (n : WaveVector) := (w n : ℂ) • a n
    let q (n : WaveVector) := (w n : ℂ) • b n
    periodicConvectionWork E p q v =
      periodicConvectionWork E p q (fun n => if frequencyMagnitude n ≤ 8 * R then v n else 0) := by
  intro p q
  have hZero (n : WaveVector) (hn : 4 * R < frequencyMagnitude n) : w n = 0 := by
    by_contra h
    exact (hw n h).2.not_ge hn.le
  have h := periodicConvectionWork_eq_cut_receiver_of_low_inputs (R₁ := 4 * R) (R₂ := 4 * R)
    E p q v (fun n hn => by simp [p, hZero n hn]) (fun n hn => by simp [q, hZero n hn])
  simpa only [show 4 * R + 4 * R = 8 * R by ring] using h

/-- The matching selected pressure coefficient is zero above the
    same output cap. -/
theorem periodicSelectedPressureCoeff_smoothInputs_eq_zero_of_output_gt
    (N : Finset WaveVector) {M R : ℝ} (w : WaveVector → ℝ)
    (hw : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R)
    (a b : WaveVector → ComplexVelocity) {q : WaveVector} (hq : 8 * R < frequencyMagnitude q) :
    periodicSelectedPressureCoeff N (fun n => (w n : ℂ) • a n) (fun n => (w n : ℂ) • b n) q = 0 := by
  have hTerm (n : WaveVector) :
      waveDot q ((w n : ℂ) • a n) * waveDot q ((w (q - n) : ℂ) • b (q - n)) = 0 := by
    by_cases hn : w n = 0
    · simp [hn]
    · have hm : w (q - n) = 0 := by
        by_contra hm
        have htri := frequencyMagnitude_add_le n (q - n)
        rw [show n + (q - n) = q by abel] at htri
        linarith only [hq, htri, (hw n hn).2, (hw (q - n) hm).2]
      simp [hm]
  simp only [periodicSelectedPressureCoeff, hTerm, Finset.sum_const_zero, neg_zero, zero_div]

#print axioms frequencyMagnitude_add_lt_of_smoothInputModes
#print axioms periodicConvectionWork_smoothInputs_eq_outputCut
#print axioms periodicSelectedPressureCoeff_smoothInputs_eq_zero_of_output_gt

end NavierStokes
