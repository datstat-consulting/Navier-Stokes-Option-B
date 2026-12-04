import PeriodicAffineHighKernelSummable
import PeriodicInfiniteSourcePairing

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- The full affine high-kernel source pairing is its absolutely
    convergent two-input Fourier series. -/
theorem SolvesOn.inner_affineHighDerivativeKernel_eq_tsum
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, t)) 0 = 0)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (Ψ : Space → Space)
    (S : Set WaveVector) (j i : Fin 3)
    (hk : Summable (periodicSourceKernelWeight (affineHighDerivativeKernel scale e center Ψ S j i))) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let H := affineHighDerivativeKernel scale e center Ψ S j i
    ⟪periodicSourceTest zero_lt_one H hk, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      ∑' z : PeriodicSourceIndex, c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z := by
  intro c H
  exact hu.inner_periodicSourceTest_eq_tsum ht hmean H hk
    (summable_norm_affineHighKernel_source_terms (hu.smoothPeriodicSolenoidal_slice ht)
      scale e center Ψ S j i).of_norm

end NavierStokes
