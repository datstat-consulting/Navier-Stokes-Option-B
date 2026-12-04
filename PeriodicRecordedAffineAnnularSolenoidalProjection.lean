import PeriodicRecordedAffineAnnularEquation

open scoped ContDiff

namespace NavierStokes

/-- The real synthesis of solenoidal coefficients on a finite section
    is smooth, periodic, and solenoidal. -/
theorem smoothPeriodicSolenoidal_periodicTerminalSectionRead
    (O : Finset WaveVector) (c : WaveVector → ComplexVelocity)
    (hSol : ∀ k ∈ O, waveDot k (c k) = 0) :
    SmoothPeriodicSolenoidal (periodicTerminalSectionRead O c) := by
  let V := periodicTerminalSectionRead O c
  let a : ModeState O := fun k => c k.1
  have hv := smooth_periodicTerminalSectionRead O c
  refine ⟨hv, ?_, fun x => ?_⟩
  · intro x i
    funext j
    simp only [periodicTerminalSectionRead, scalarPolynomial, modeCharacter_periodic]
  have hPoly (i : Fin 3) : (fun y => velocityPolynomial O a y i) = scalarPolynomial O (fun k => c k i) := by
    funext y
    apply Finset.sum_congr rfl
    intro k hk
    change modeValue O a k i * modeCharacter k y = c k i * modeCharacter k y
    rw [modeValue_of_mem a hk]
  have hDiv := velocityPolynomial_solenoidal (S := O) (a := a)
    (fun k => hSol k.1 k.2) x
  simp_rw [hPoly] at hDiv
  have hJet (i : Fin 3) :
      fderiv ℝ V x (basis i) i =
        (complexSpatialDerivative i (scalarPolynomial O (fun k => c k i)) x).re := by
    let f := scalarPolynomial O (fun k => c k i)
    let P : Space →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hReal := Complex.reCLM.hasFDerivAt.comp x
      (((smooth_scalarPolynomial O (fun k => c k i)).differentiable (by simp) x).hasFDerivAt)
    change HasFDerivAt (fun y => (f y).re) (Complex.reCLM.comp (fderiv ℝ f x)) x at hReal
    have hProj := P.hasFDerivAt.comp x ((hv.differentiable (by simp) x).hasFDerivAt)
    have hSame : fderiv ℝ (fun y => (f y).re) x =
        P.comp (fderiv ℝ V x) := hProj.fderiv
    rw [hReal.fderiv] at hSame
    exact congrArg (fun A : Space →L[ℝ] ℝ => A (basis i)) hSame.symm
  change (∑ i, fderiv ℝ V x (basis i) i) = 0
  simp_rw [hJet, ← Complex.re_sum, hDiv, Complex.zero_re]

/-- Restricting the real velocity to a finite section preserves solenoidality. -/
theorem smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector) :
    SmoothPeriodicSolenoidal (periodicTerminalAnnularVelocity O w) :=
  smoothPeriodicSolenoidal_periodicTerminalSectionRead O (velocityFourierCoeff w)
    (fun k _ => velocityFourierCoeff_solenoidal hw k)

end NavierStokes
