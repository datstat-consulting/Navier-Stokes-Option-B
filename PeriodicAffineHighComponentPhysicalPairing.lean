import PeriodicAffineHighInputCoefficients
import PeriodicAffineHighKernelInfinitePairing

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- Each affine high-convection component is exactly the real-velocity
    Fourier source paired with its unrestricted kernel test. -/
theorem SolvesOn.integral_affineHighComponent_eq_source
    {T ν t M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, t)) 0 = 0)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ) (j i : Fin 3)
    (hk : Summable (periodicSourceKernelWeight
      (affineHighDerivativeKernel scale e center Ψ {n | M < frequencyMagnitude n} j i))) :
    let B := scale⁻¹ • e.toContinuousLinearMap
    let w (x : Space) := u (x, t)
    let F := affineHighDerivativeProfile scale e Ψ j i
    let H := affineHighDerivativeKernel scale e center Ψ {n | M < frequencyMagnitude n} j i
    (∫ y, F y * (((w (B y + center) j - periodicLowFrequencyVelocity M w (B y + center) j : ℝ) : ℂ) *
      (w (B y + center) i : ℂ))) =
      ⟪periodicSourceTest zero_lt_one H hk, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ := by
  classical
  intro B w F H
  let S : Set WaveVector := {n | M < frequencyMagnitude n}
  let c := velocityFourierCoeff w
  let a := affineHighFirstInputCoefficient c S j
  let b := affineHighSecondInputCoefficient c i
  have hw : SmoothPeriodicSolenoidal w := hu.smoothPeriodicSolenoidal_slice ht
  have ha : Summable (fun q => ‖a q‖) := (affineHighInputCoefficients_summable hw S j i).1
  have hb : Summable (fun q => ‖b q‖) := (affineHighInputCoefficients_summable hw S j i).2
  have hF : Continuous F := continuous_affineHighDerivativeProfile scale e hΨ j i
  have hFc : HasCompactSupport F := hc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_affineHighDerivativeProfile_subset scale e Ψ j i)
  have hfirst (y : Space) : (∑' q : WaveVector × Fin 3, a q * modeCharacter q.1 (B y + center)) =
      ((w (B y + center) j - periodicLowFrequencyVelocity M w (B y + center) j : ℝ) : ℂ) := by
    rw [affineHighFirstInput_series_eq hw S j (B y + center)]
    exact (complex_periodicHighFrequencyVelocity_eq_threshold_tsum hw hmean M (B y + center) j).symm
  have hsecond (y : Space) : (∑' q : WaveVector × Fin 3, b q * modeCharacter q.1 (B y + center)) =
      (w (B y + center) i : ℂ) := affineHighSecondInput_series_eq hw i (B y + center)
  have hterm (z : PeriodicSourceIndex) : a z.1 * b z.2 * affineScalarFourierTest B center F (z.1.1 + z.2.1) =
      c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z := by
    by_cases hn : M < frequencyMagnitude z.1.1 <;> by_cases hj : z.1.2 = j <;> by_cases hi : z.2.2 = i <;>
      simp [a, b, H, F, B, S, affineHighFirstInputCoefficient, affineHighSecondInputCoefficient,
        affineHighDerivativeKernel, hn, hj, hi]
  have hsource := hu.inner_affineHighDerivativeKernel_eq_tsum ht hmean scale e center Ψ S j i hk
  calc
    _ = ∫ y, F y * ((∑' q : WaveVector × Fin 3, a q * modeCharacter q.1 (B y + center)) *
        (∑' q : WaveVector × Fin 3, b q * modeCharacter q.1 (B y + center))) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hfirst y, hsecond y]
    _ = ∑' z : PeriodicSourceIndex, a z.1 * b z.2 * affineScalarFourierTest B center F (z.1.1 + z.2.1) :=
      integral_affineProfile_mul_twoFourierSeries Prod.fst Prod.fst B center hF hFc ha hb
    _ = ∑' z : PeriodicSourceIndex, c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z := tsum_congr hterm
    _ = _ := hsource.symm

end NavierStokes
