import PeriodicAffineResidualKernel

open MeasureTheory Set

namespace NavierStokes

/-- Expand a real bilinear chart pairing into input coordinates. -/
theorem complex_dotVelocity_linearMaps
    (A B : Space →L[ℝ] Space) (v w : Space) :
    (dotVelocity (A v) (B w) : ℂ) =
      ∑ j : Fin 3, ∑ i : Fin 3, (v j : ℂ) * (w i : ℂ) *
        (dotVelocity (A (basis j)) (B (basis i)) : ℂ) := by
  calc
    _ = ∑ l : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3,
        ((v j : ℂ) * (A (basis j) l : ℂ)) * ((w i : ℂ) * (B (basis i) l : ℂ)) := by
      simp only [dotVelocity, Complex.ofReal_sum, Complex.ofReal_mul]
      simp_rw [complex_coordinate_linearMap A v, complex_coordinate_linearMap B w]
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_comm
    _ = ∑ j : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3,
        ((v j : ℂ) * (A (basis j) l : ℂ)) * ((w i : ℂ) * (B (basis i) l : ℂ)) := Finset.sum_comm
    _ = ∑ j : Fin 3, ∑ i : Fin 3, ∑ l : Fin 3,
        ((v j : ℂ) * (A (basis j) l : ℂ)) * ((w i : ℂ) * (B (basis i) l : ℂ)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := by
      simp only [dotVelocity, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring

end NavierStokes
