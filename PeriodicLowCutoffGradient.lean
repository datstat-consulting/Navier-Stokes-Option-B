import PeriodicLowCutoffStoppedDrift

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

set_option maxHeartbeats 5000000 in
/-- The gradient of the actual cutoff Taylor drift has the local Hessian
    contribution and the explicit derivative-of-cutoff contribution. -/
theorem periodicLowCutoffTaylorCoefficients_gradient_bound_of_hessian
    (scale M : ℝ) (F : Space ≃L[ℝ] Space) (center : Space) (w : Space → Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {H R K : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hχ₁ : ∀ y, |χ y| ≤ 1) (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (e i)| ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (hessian : ∀ y ∈ Metric.closedBall (0 : V) R,
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale F
        (periodicLowFrequencyVelocity M w) center)) y‖ ≤ H) :
    ∀ i j : Fin 3, ∀ y : V,
      |(∂ₛ (e i) (periodicLowCutoffTaylorCoefficients χ hχ hc scale M F center w j)) y| ≤
        H * R + K * (H * R ^ 2) := by
  let S := annularCutoffModes M
  let θ := periodicLowParameters S scale F center (velocityFourierCoeff w)
  let b (y : V) := periodicLowVelocityFromParameters S (θ, y)
  let r (y : V) := affineTaylorDrift (periodicLowVelocityFromParameters S) (θ, y)
  have hb : b = euclideanParabolicLowVelocity scale F (periodicLowFrequencyVelocity M w) center :=
    funext (periodicLowVelocityFromParameters_eq scale M F center w)
  have hbsmooth : ContDiff ℝ ∞ b := hb.symm ▸
    smooth_euclideanParabolicLowVelocity scale F (smooth_periodicLowFrequencyVelocity M w) center
  have hrsmooth : ContDiff ℝ ∞ r :=
    (smooth_affineTaylorDrift (smooth_periodicLowVelocityFromParameters S)).comp
      (contDiff_const.prodMk contDiff_id)
  have hh : ∀ z ∈ Metric.closedBall (0 : V) R, ‖fderiv ℝ (fderiv ℝ b) z‖ ≤ H := by
    rw [hb]
    exact hessian
  have hlocal (y : V) (hy : y ∈ tsupport χ) : ‖r y‖ ≤ H * R ^ 2 ∧ ‖fderiv ℝ r y‖ ≤ H * R := by
    exact affineTaylorDrift_closedBall_bounds (hbsmooth.differentiable (by simp))
      ((contDiff_infty_iff_fderiv.mp hbsmooth).2.differentiable (by simp)) hR hH hh y (hsupp hy)
  intro i j y
  have hder : (∂ₛ (e i) (periodicLowCutoffTaylorCoefficients χ hχ hc scale M F center w j)) y =
      χ y * fderiv ℝ (fun z => r z j) y (e i) + r y j * fderiv ℝ χ y (e i) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (fun z => χ z * r z j) y (e i) = _
    have h := ((hχ.differentiable (by simp) y).hasFDerivAt).mul
      ((((EuclideanSpace.proj j).contDiff.comp hrsmooth).differentiable (by simp) y).hasFDerivAt)
    exact congrArg (fun L : V →L[ℝ] ℝ => L (e i)) h.fderiv
  rw [hder]
  by_cases hy : y ∈ tsupport χ
  · have hval : |r y j| ≤ H * R ^ 2 :=
      (Real.norm_eq_abs (r y j) ▸ PiLp.norm_apply_le (r y) j).trans (hlocal y hy).1
    have hD : |fderiv ℝ (fun z => r z j) y (e i)| ≤ H * R := by
      let π : V →L[ℝ] ℝ := EuclideanSpace.proj j
      have heq := (π.hasFDerivAt.comp y ((hrsmooth.differentiable (by simp) y).hasFDerivAt)).fderiv
      change |fderiv ℝ (π ∘ r) y (e i)| ≤ H * R
      rw [heq]
      have hnorm := (fderiv ℝ r y).le_of_opNorm_le (hlocal y hy).2 (e i)
      rw [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one] at hnorm
      change |fderiv ℝ r y (e i) j| ≤ H * R
      exact (Real.norm_eq_abs (fderiv ℝ r y (e i) j) ▸
        PiLp.norm_apply_le (fderiv ℝ r y (e i)) j).trans hnorm
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hχ₁ y)).trans hD)
      ((mul_le_mul hval (hχ' i y) (abs_nonneg _) (mul_nonneg hH (sq_nonneg _))).trans_eq (mul_comm _ _))
  · rw [image_eq_zero_of_notMem_tsupport hy, fderiv_of_notMem_tsupport ℝ hy]
    simp only [zero_mul, ContinuousLinearMap.zero_apply, mul_zero, add_zero, abs_zero]
    exact add_nonneg (mul_nonneg hH hR) (mul_nonneg hK (mul_nonneg hH (sq_nonneg _)))

end NavierStokes
