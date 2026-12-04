import PeriodicAffineHighDerivativeKernel
import PeriodicAffineBilinearCoordinates

open MeasureTheory Set

namespace NavierStokes

set_option maxHeartbeats 5000000 in
/-- At a chart point, finite Fourier representations of the high advector
    and velocity give the component kernel integrand exactly. -/
theorem affineHighDerivative_pointwise_finite_modes
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center y : Space) (Ψ : Space → Space)
    (v w : Space) (N K : Finset WaveVector) (c d : WaveVector → ComplexVelocity)
    (hv : ∀ j : Fin 3, (v j : ℂ) =
      ∑ n ∈ N, c n j * modeCharacter n ((scale⁻¹ • e.toContinuousLinearMap) y + center))
    (hw : ∀ i : Fin 3, (w i : ℂ) =
      ∑ k ∈ K, d k i * modeCharacter k ((scale⁻¹ • e.toContinuousLinearMap) y + center)) :
    (dotVelocity (fderiv ℝ Ψ y (scale⁻¹ • e.symm v))
      (spatialTranspose (scale⁻¹ • e.toContinuousLinearMap) w) : ℂ) =
      ∑ j : Fin 3, ∑ i : Fin 3, ∑ n ∈ N, ∑ k ∈ K,
        c n j * d k i * (affineHighDerivativeProfile scale e Ψ j i y *
          modeCharacter (n + k) ((scale⁻¹ • e.toContinuousLinearMap) y + center)) := by
  let A := (fderiv ℝ Ψ y).comp (scale⁻¹ • e.symm.toContinuousLinearMap)
  let B := spatialTranspose (scale⁻¹ • e.toContinuousLinearMap)
  have heq := complex_dotVelocity_linearMaps A B v w
  change (dotVelocity (A v) (B w) : ℂ) = _
  rw [heq]
  simp_rw [hv, hw]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro k hk
  rw [modeCharacter_add]
  simp only [A, B, affineHighDerivativeProfile, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply]
  ring

end NavierStokes
