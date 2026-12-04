import AffineTransportWork

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- A compact chart test has zero constant Fourier mode after a spatial
    derivative. -/
theorem integral_dotVelocity_fderiv_compact_constant_eq_zero
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (v w : Space) :
    (∫ x, dotVelocity (fderiv ℝ Ψ x v) w) = 0 := by
  have hdiv : ∀ x, spatialDivergence (fun _ => v) x = 0 := by
    intro x
    simp [spatialDivergence, coordinateDerivative]
  have h := integral_dotVelocity_transport_eq_neg_of_divergence_zero
    (W := fun _ => w) (Ψ := Ψ) (v := fun _ => v)
    contDiff_const hΨ contDiff_const hc hdiv
  have hzero : (∫ x, dotVelocity (Ψ x) (fderiv ℝ (fun _ : Space => w) x v)) = 0 := by
    simp [dotVelocity]
  rw [hzero] at h
  exact neg_eq_zero.mp h.symm

end NavierStokes
