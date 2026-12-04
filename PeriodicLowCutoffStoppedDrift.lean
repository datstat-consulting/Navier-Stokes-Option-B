import PeriodicLowFrequencyCutoffResidual
import AffineCutoffDriftBounds

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- Conjugating a differentiable spatial field by the Euclidean coordinate
    equivalence preserves its coordinate divergence. -/
theorem euclidean_chart_divergence_eq {v : Space → Space}
    (hv : Differentiable ℝ v) (y : V) :
    (∑ i : Fin 3, fderiv ℝ (fun z : V => (chart.symm (v (chart z))) i) y
      (EuclideanSpace.basisFun (Fin 3) ℝ i)) = spatialDivergence v (chart y) := by
  unfold spatialDivergence
  apply Finset.sum_congr rfl
  intro i _
  have hi : Differentiable ℝ (fun z : Space => v z i) :=
    (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).differentiable.comp hv
  have hd : HasFDerivAt (fun z : V => v (chart z) i)
      ((fderiv ℝ (fun z : Space => v z i) (chart y)).comp chart.toContinuousLinearMap) y :=
    (hi (chart y)).hasFDerivAt.comp y chart.hasFDerivAt
  change fderiv ℝ (fun z : V => v (chart z) i) y
    (EuclideanSpace.basisFun (Fin 3) ℝ i) = coordinateDerivative i (fun z => v z i) (chart y)
  rw [hd.fderiv]
  have hb : chart (EuclideanSpace.basisFun (Fin 3) ℝ i) = basis i := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  change fderiv ℝ (fun z : Space => v z i) (chart y)
    (chart (EuclideanSpace.basisFun (Fin 3) ℝ i)) = _
  rw [hb]
  rfl

set_option maxHeartbeats 5000000 in
/-- The actual periodic low-frequency remainder supplies the cutoff drift
    amplitude and divergence bounds from a Hessian bound on the chart. -/
theorem SolvesOn.periodicLowCutoffTaylorCoefficients_bounds_of_hessian
    {T ν t M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (scale : ℝˣ) (e : Space ≃L[ℝ] Space) (x : Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {H R K : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (hessian : ∀ y ∈ Metric.closedBall (0 : V) R,
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale e
        (periodicLowFrequencyVelocity M (fun z => u (z, t))) x)) y‖ ≤ H) :
    let q := periodicLowCutoffTaylorCoefficients χ hχ hc scale M e x (fun z => u (z, t))
    (∀ i y, |q i y| ≤ H * R ^ 2) ∧
      (∀ y, |schwartzDriftDivergence q y| ≤ 3 * ((H * R ^ 2) * K)) := by
  let S := annularCutoffModes M
  let w (z : Space) := u (z, t)
  let U := periodicLowFrequencyVelocity M w
  let θ := periodicLowParameters S scale e x (velocityFourierCoeff w)
  let b (y : V) := periodicLowVelocityFromParameters S (θ, y)
  let r (y : V) := affineTaylorDrift (periodicLowVelocityFromParameters S) (θ, y)
  have hb : b = euclideanParabolicLowVelocity scale e U x :=
    funext (periodicLowVelocityFromParameters_eq scale M e x w)
  have hbsmooth : ContDiff ℝ ∞ b := hb.symm ▸
    smooth_euclideanParabolicLowVelocity scale e (smooth_periodicLowFrequencyVelocity M w) x
  have hrsmooth : ContDiff ℝ ∞ r :=
    (smooth_affineTaylorDrift (smooth_periodicLowVelocityFromParameters S)).comp
      (contDiff_const.prodMk contDiff_id)
  have hlocal (y : V) (hy : y ∈ tsupport χ) : ‖r y‖ ≤ H * R ^ 2 := by
    have hh : ∀ z ∈ Metric.closedBall (0 : V) R, ‖fderiv ℝ (fderiv ℝ b) z‖ ≤ H := by
      rw [hb]
      exact hessian
    have hr := affineTaylorDrift_closedBall_bounds (hbsmooth.differentiable (by simp))
      ((contDiff_infty_iff_fderiv.mp hbsmooth).2.differentiable (by simp)) hR hH hh y (hsupp hy)
    exact hr.1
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
  apply schwartzCutoffDrift_bounds_of_divergence_free χ hχ hc r hrsmooth hdiv
    (mul_nonneg hH (sq_nonneg _)) hK hχ₁ hχ'
  intro y hy i
  exact (Real.norm_eq_abs (r y i) ▸ PiLp.norm_apply_le (r y) i).trans (hlocal y hy)

end NavierStokes
