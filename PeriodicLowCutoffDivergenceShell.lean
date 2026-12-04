import PeriodicLowCutoffStoppedDrift
import AffineCutoffDriftDivergence

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 5000000 in
/-- The cutoff divergence of the actual periodic Taylor remainder is
    exactly the boundary derivative of the cutoff. -/
theorem SolvesOn.periodicLowCutoffTaylorCoefficients_divergence
    {T ν t M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (scale : ℝˣ) (e : Space ≃L[ℝ] Space) (x : Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (y : V) :
    schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients χ hχ hc scale M e x
      (fun z => u (z, t))) y =
      ∑ i : Fin 3,
        (chart.symm (parabolicAffineRemainderDrift scale e
          (periodicLowFrequencyVelocity M (fun z => u (z, t))) x (chart y))) i *
          fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  let S := annularCutoffModes M
  let w (z : Space) := u (z, t)
  let U := periodicLowFrequencyVelocity M w
  let θ := periodicLowParameters S scale e x (velocityFourierCoeff w)
  let r (y : V) := affineTaylorDrift (periodicLowVelocityFromParameters S) (θ, y)
  have hrsmooth : ContDiff ℝ ∞ r :=
    (smooth_affineTaylorDrift (smooth_periodicLowVelocityFromParameters S)).comp
      (contDiff_const.prodMk contDiff_id)
  let v := parabolicAffineRemainderDrift scale e U x
  have hv : Differentiable ℝ v :=
    (contDiff_parabolicAffineRemainderDrift scale e
      ((smooth_periodicLowFrequencyVelocity M w).of_le (by simp)) x).differentiable one_ne_zero
  have hr_eq : r = fun y => chart.symm (v (chart y)) := by
    funext y
    exact affineTaylorDrift_periodicLowParameters_eq scale M e x w y
  have hdiv (y : V) : ∑ i : Fin 3,
      fderiv ℝ (fun z => r z i) y (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0 := by
    rw [hr_eq, euclidean_chart_divergence_eq hv]
    exact spatialDivergence_parabolicAffineRemainderDrift scale e
      ((smooth_periodicLowFrequencyVelocity M w).differentiable (by simp))
      (hu.periodicLowFrequencyVelocity_divergence_zero ht) x (chart y)
  have h := schwartzCutoffDrift_divergence_of_divergence_free χ hχ hc r hrsmooth hdiv y
  change schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients χ hχ hc scale M e x w) y =
    ∑ i : Fin 3, r y i * fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i) at h
  rw [h, hr_eq]

/-- The cutoff-divergence correction vanishes on every neighborhood where
    the spatial cutoff is constant. -/
theorem SolvesOn.periodicLowCutoffTaylorCoefficients_divergence_zero_of_locally_constant
    {T ν t M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (scale : ℝˣ) (e : Space ≃L[ℝ] Space) (x : Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (y : V) {c : ℝ} (hconst : χ =ᶠ[𝓝 y] fun _ => c) :
    schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients χ hχ hc scale M e x
      (fun z => u (z, t))) y = 0 := by
  have hd : fderiv ℝ χ y = 0 :=
    (hconst.fderiv_eq (𝕜 := ℝ)).trans (hasFDerivAt_const (x := y) (c := c)).fderiv
  rw [hu.periodicLowCutoffTaylorCoefficients_divergence ht scale e x χ hχ hc y, hd]
  simp

/-- If the cutoff is one on the inner ball and zero outside the outer
    ball, its drift-divergence correction is confined to the shell. -/
theorem SolvesOn.periodicLowCutoffTaylorCoefficients_divergence_zero_off_shell
    {T ν t M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (scale : ℝˣ) (e : Space ≃L[ℝ] Space) (x : Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {R : ℝ} (hin : ∀ y, ‖y‖ < R → χ y = 1)
    (hout : ∀ y, 2 * R < ‖y‖ → χ y = 0) (y : V)
    (hy : ‖y‖ < R ∨ 2 * R < ‖y‖) :
    schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients χ hχ hc scale M e x
      (fun z => u (z, t))) y = 0 := by
  rcases hy with hy | hy
  · apply hu.periodicLowCutoffTaylorCoefficients_divergence_zero_of_locally_constant
      ht scale e x χ hχ hc y (c := 1)
    have hnear : ∀ᶠ z in 𝓝 y, ‖z‖ < R :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hy
    exact hnear.mono fun z hz => hin z hz
  · apply hu.periodicLowCutoffTaylorCoefficients_divergence_zero_of_locally_constant
      ht scale e x χ hχ hc y (c := 0)
    have hnear : ∀ᶠ z in 𝓝 y, 2 * R < ‖z‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hy
    exact hnear.mono fun z hz => hout z hz

end NavierStokes
