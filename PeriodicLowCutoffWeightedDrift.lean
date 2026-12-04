import PeriodicLowCutoffStoppedDrift
import PeriodicLowFrequencyHessian

open MeasureTheory Set
open scoped ContDiff SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- Keep the spatial quadratic factor of the actual periodic Taylor drift.
    The cutoff derivative is the only contribution to its divergence. -/
theorem SolvesOn.periodicLowCutoffTaylorCoefficients_weighted_bounds_of_hessian
    {T ν t M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (scale : ℝˣ) (e : Space ≃L[ℝ] Space) (x : Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {H K : ℝ} (hH : 0 ≤ H) (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K)
    (hessian : ∀ y : V,
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale e
        (periodicLowFrequencyVelocity M (fun z => u (z, t))) x)) y‖ ≤ H) :
    let ρ := periodicLowCutoffTaylorCoefficients χ hχ hc scale M e x (fun z => u (z, t))
    (∀ i y, |ρ i y| ≤ H * ‖y‖ ^ 2) ∧
      (∀ y, |schwartzDriftDivergence ρ y| ≤ (3 * (H * K)) * ‖y‖ ^ 2) := by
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
  have hlocal (y : V) : ‖r y‖ ≤ H * ‖y‖ ^ 2 := by
    have hh (z : V) (_ : z ∈ Metric.closedBall (0 : V) ‖y‖) : ‖fderiv ℝ (fderiv ℝ b) z‖ ≤ H := by
      rw [hb]
      exact hessian z
    exact (affineTaylorDrift_closedBall_bounds (hbsmooth.differentiable (by simp))
      ((contDiff_infty_iff_fderiv.mp hbsmooth).2.differentiable (by simp)) (norm_nonneg y) hH hh y
      (by rw [Metric.mem_closedBall, dist_zero_right])).1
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
  have hR (i : Fin 3) (y : V) : |r y i| ≤ H * ‖y‖ ^ 2 :=
    (Real.norm_eq_abs (r y i) ▸ PiLp.norm_apply_le (r y) i).trans (hlocal y)
  let ρ := schwartzCutoffDrift χ hχ hc r hrsmooth
  change (∀ i y, |ρ i y| ≤ H * ‖y‖ ^ 2) ∧ (∀ y, |schwartzDriftDivergence ρ y| ≤ (3 * (H * K)) * ‖y‖ ^ 2)
  constructor
  · intro i y
    change |χ y * r y i| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ y)).trans (hR i y)
  · intro y
    rw [schwartzCutoffDrift_divergence_of_divergence_free χ hχ hc r hrsmooth hdiv y]
    calc
      _ ≤ ∑ i : Fin 3, |r y i * fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, (H * ‖y‖ ^ 2) * K := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hR i y) (hχ' i y) (abs_nonneg _) (by positivity)
      _ = _ := by simp [nsmul_eq_mul]; ring

set_option maxHeartbeats 2900000 in
/-- The weighted concrete drift uses the manuscript's heat-floor exponent
    with a constant chosen before the cutoff radius and affine scale. -/
theorem SolvesOn.exists_periodicLowCutoffTaylor_heatFloor_weighted_bounds
    {T ν E D : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) → ∀ M ≥ 1,
      M ≤ D * (scale : ℝ) ^ (5 / 9 : ℝ) →
      ∀ F : Space ≃L[ℝ] Space, ‖F.toContinuousLinearMap‖ ≤ E → ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ x : Space, ∀ χ : V → ℝ, ∀ (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ),
      (∀ y, |χ y| ≤ 1) → ∀ K ≥ (0 : ℝ),
      (∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K) →
      let ρ := periodicLowCutoffTaylorCoefficients χ hχ hc scale M F x (fun z => u (z, t))
      (∀ i y, |ρ i y| ≤ (C * (scale : ℝ) ^ (-(19 / 18 : ℝ))) * ‖y‖ ^ 2) ∧
        (∀ y, |schwartzDriftDivergence ρ y| ≤ (3 * ((C * (scale : ℝ) ^ (-(19 / 18 : ℝ))) * K)) * ‖y‖ ^ 2) := by
  obtain ⟨A, hA, hhessian⟩ := hu.exists_euclideanParabolicLowVelocity_hessian_bound (L := E) hν hE
  let C := A * D ^ (7 / 2 : ℝ)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t ht scale hscale M hM hcut F hF hFi x χ hχ hc hχ₁ K _ hχ' ρ
  let a : ℝ := scale
  have ha : 0 < a := zero_lt_one.trans_le hscale
  have hpow : a⁻¹ ^ (3 : ℕ) * (a ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ) = a ^ (-(19 / 18 : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ha.le, ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
    norm_num
  have hM' : M ^ (7 / 2 : ℝ) ≤ D ^ (7 / 2 : ℝ) * (a ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ) := by
    rw [← Real.mul_rpow hD (by positivity)]
    exact Real.rpow_le_rpow (zero_le_one.trans hM) hcut (by norm_num)
  have hh (y : V) : ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity scale F
      (periodicLowFrequencyVelocity M (fun z => u (z, t))) x)) y‖ ≤ C * a ^ (-(19 / 18 : ℝ)) := by
    calc
      _ ≤ A * (a⁻¹ ^ 3 * M ^ (7 / 2 : ℝ)) := hhessian t ht a ha M hM F hF hFi x y
      _ ≤ A * (a⁻¹ ^ 3 * (D ^ (7 / 2 : ℝ) * (a ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM' (by positivity)) hA
      _ = _ := by rw [← hpow]; dsimp only [C]; ring
  exact hu.periodicLowCutoffTaylorCoefficients_weighted_bounds_of_hessian ht scale F x χ hχ hc
    (by positivity) hχ₁ hχ' hh

#print axioms SolvesOn.periodicLowCutoffTaylorCoefficients_weighted_bounds_of_hessian
#print axioms SolvesOn.exists_periodicLowCutoffTaylor_heatFloor_weighted_bounds

end NavierStokes
