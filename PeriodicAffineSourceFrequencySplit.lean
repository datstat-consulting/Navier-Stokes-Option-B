import PeriodicAffineResidualSource

open MeasureTheory Set

namespace NavierStokes

/-- The affine source integrand separates into a term at the sum of the
    input frequencies and terms at the second input frequency. This is the
    algebraic split needed before applying Fourier-profile estimates. -/
theorem affineResidualSourceIntegrand_eq_frequency_split
    (a : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (Ψ : Space → Space)
    (n k : WaveVector) (j i : Fin 3) (y : Space) :
    let B := a⁻¹ • e.toContinuousLinearMap
    let P := (B.comp e.symm.toContinuousLinearMap) (basis j)
    let Q := ((B.comp (fderiv ℝ Ψ y)).comp e.symm.toContinuousLinearMap) (basis j)
    affineResidualReceiverKernel a e center Ψ n j y i * modeCharacter k (B y + center) =
      (a⁻¹ ^ 2 : ℂ) * (P i : ℂ) * modeCharacter n center *
        modePhase n (e (Ψ y)) * modeCharacter k (B y + center) +
      (a⁻¹ : ℂ) * (Q i : ℂ) * modeCharacter (n + k) (B y + center) -
      (a⁻¹ : ℂ) * (Q i : ℂ) * modeCharacter n center * modeCharacter k (B y + center) -
      (a⁻¹ : ℂ) * (Q i : ℂ) * modeCharacter n center * modePhase n (B y) *
        modeCharacter k (B y + center) := by
  dsimp only [affineResidualReceiverKernel, modeCharacterTaylorRemainder]
  rw [add_sub_cancel_left, modeCharacter_add]
  rw [add_comm center]
  ring

end NavierStokes
