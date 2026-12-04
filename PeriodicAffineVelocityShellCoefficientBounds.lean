import AffineCutoffShellVelocityProfile
import CutoffSecondDirectionalDerivative
import PeriodicLowCutoffGradient

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The actual shell coefficients are bounded by the fixed cutoff derivatives,
    the inverse frame, and the stopped Taylor drift and its partials. -/
theorem affineCutoffShellVelocity_coefficients_le_cutoffTaylor
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ y, |χ y| ≤ 1)
    (scale M ν : ℝ) (hν : 0 ≤ ν) (e : Space ≃L[ℝ] Space) (center : Space) (w : Space → Space)
    {G H E Q Q' : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H) (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q')
    (he : ‖e.symm.toContinuousLinearMap‖ ≤ E) :
    let χS := χ ∘ chart.symm
    let q := periodicLowCutoffTaylorCoefficients χ hχ hc scale M e center w
    let low := parabolicAffineRemainderDrift scale e (periodicLowFrequencyVelocity M w) center
    let a := affineCutoffShellVelocityCoefficient e ν χS low
    let b := affineCutoffShellDirectionalCoefficient e ν χS low
    let d := affineCutoffShellDirection e
    (∀ x ∈ tsupport χS, ‖fderiv ℝ χS x‖ ≤ G) →
    (∀ x ∈ tsupport χS, ‖fderiv ℝ (fderiv ℝ χS) x‖ ≤ H) →
    (∀ i : Fin 3, ∀ y : V, |q i y| ≤ Q) →
    (∀ i : Fin 3, ∀ y : V, |LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i) (q i) y| ≤ Q') →
    (∀ x ∈ tsupport χS, ‖a x‖ ≤ G * Q + ν * (3 * H * E ^ 2)) ∧
    (∀ i : Fin 3 ⊕ Fin 3, ∀ x ∈ tsupport χS, ‖b i x‖ ≤ 2 * ν * G * E + 2 * Q) ∧
    (∀ i : Fin 3 ⊕ Fin 3, ∀ x ∈ tsupport χS, ‖fderiv ℝ (b i) x (d i)‖ ≤
      2 * ν * H * E ^ 2 + (G * Q + 2 * Q')) ∧
    (∀ i, ‖d i‖ ≤ max E 1) := by
  intro χS q low a b d hχgrad hχhess hq hqder
  let ρ (x : Space) : Space := fun i => q i (chart.symm x)
  obtain ⟨ha, hb⟩ := affineCutoffShellVelocity_transport_eq_cutoffTaylorCoefficients χ hχ hc scale M ν e center w
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hχgradDiff : ContDiff ℝ ∞ (fderiv ℝ χS) := hχS.fderiv_right (by simp)
  have hbasis (i : Fin 3) : ‖basis i‖ ≤ (1 : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    by_cases h : j = i <;> simp [basis, Pi.single_apply, h]
  have hdir (i : Fin 3) : ‖e.symm (basis i)‖ ≤ E :=
    ((e.symm.toContinuousLinearMap.le_of_opNorm_le he) (basis i)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbasis i) hE)
  have hχ' (x : Space) : ‖1 - χS x‖ ≤ (2 : ℝ) := by
    have hx : ‖χS x‖ ≤ 1 := by simpa only [χS, Function.comp_apply, Real.norm_eq_abs] using hχ₁ (chart.symm x)
    calc
      _ ≤ ‖(1 : ℝ)‖ + ‖χS x‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (by simp) hx
      _ = 2 := by norm_num
  have hρ (x : Space) : ‖ρ x‖ ≤ Q := (pi_norm_le_iff_of_nonneg hQ).mpr fun i => by
    simpa only [ρ, Real.norm_eq_abs] using hq i (chart.symm x)
  have hρder (i : Fin 3) (x : Space) : ‖fderiv ℝ (fun y => ρ y i) x (basis i)‖ ≤ Q' := by
    have hb : chart.symm (basis i) = EuclideanSpace.basisFun (Fin 3) ℝ i := by
      apply chart.injective
      rw [chart.apply_symm_apply, EuclideanSpace.basisFun_apply]
      rfl
    have hqf := ((q i).smooth ⊤).differentiable (by simp) (chart.symm x)
    have hder := (hqf.hasFDerivAt.comp x chart.symm.hasFDerivAt).fderiv
    change ‖fderiv ℝ ((q i : V → ℝ) ∘ chart.symm) x (basis i)‖ ≤ _
    rw [hder, ContinuousLinearMap.comp_apply]
    change ‖fderiv ℝ (q i : V → ℝ) (chart.symm x) (chart.symm (basis i))‖ ≤ _
    rw [hb, ← SchwartzMap.lineDerivOp_apply_eq_fderiv, Real.norm_eq_abs]
    exact hqder i (chart.symm x)
  have hD₂ (x : Space) (hx : x ∈ tsupport χS) (i : Fin 3) :
      ‖fderiv ℝ (fun y => fderiv ℝ χS y (e.symm (basis i))) x (e.symm (basis i))‖ ≤ H * E ^ 2 := by
    let v := e.symm (basis i)
    rw [cutoff_second_directional_eq_fderiv_fderiv χS hχS]
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ χS) x v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((H * E) * E) := mul_le_mul
        (((fderiv ℝ (fderiv ℝ χS) x).le_opNorm v).trans
          (mul_le_mul (hχhess x hx) (hdir i) (norm_nonneg _) hH)) (hdir i) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hlap : ‖metricCutoffLaplacian e χS x‖ ≤ 3 * H * E ^ 2 := by
      unfold metricCutoffLaplacian
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hD₂ x hx i).trans_eq ?_)
      simp [nsmul_eq_mul, mul_assoc]
    change ‖affineCutoffShellVelocityCoefficient e ν χS low x‖ ≤ _
    rw [ha]
    refine (norm_sub_le _ _).trans ?_
    apply add_le_add
    · exact ((fderiv ℝ χS x).le_opNorm _).trans (mul_le_mul (hχgrad x hx) (hρ x) (norm_nonneg _) hG)
    · rw [norm_mul, Real.norm_of_nonneg hν]
      exact mul_le_mul_of_nonneg_left hlap hν
  · intro i x hx
    rcases i with i | i
    · change ‖(-2 * ν) * fderiv ℝ χS x (e.symm (basis i))‖ ≤ _
      rw [norm_mul, show ‖(-2 : ℝ) * ν‖ = 2 * ν by simp [Real.norm_eq_abs, abs_of_nonneg hν]]
      have h := ((fderiv ℝ χS x).le_opNorm (e.symm (basis i))).trans
        (mul_le_mul (hχgrad x hx) (hdir i) (norm_nonneg _) hG)
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by linarith [show 0 ≤ 2 * Q by positivity])
    · change ‖affineCutoffShellDirectionalCoefficient e ν χS low (Sum.inr i) x‖ ≤ _
      rw [hb, norm_neg, norm_mul]
      exact (mul_le_mul (hχ' x) (norm_le_pi_norm (ρ x) i |>.trans (hρ x)) (norm_nonneg _) (by norm_num)).trans
        (le_add_of_nonneg_left (by positivity))
  · intro i x hx
    rcases i with i | i
    · let v := e.symm (basis i)
      have hfirst : DifferentiableAt ℝ (fun y => fderiv ℝ χS y v) x :=
        ((hχgradDiff.clm_apply contDiff_const).differentiable (by simp)) x
      change ‖fderiv ℝ (fun y => (-2 * ν) * fderiv ℝ χS y v) x v‖ ≤ _
      rw [fderiv_const_mul hfirst, ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul,
        show ‖(-2 : ℝ) * ν‖ = 2 * ν by simp [Real.norm_eq_abs, abs_of_nonneg hν]]
      calc
        _ ≤ (2 * ν) * (H * E ^ 2) := mul_le_mul_of_nonneg_left (hD₂ x hx i) (by positivity)
        _ = 2 * ν * H * E ^ 2 := by ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hbfun : b (Sum.inr i) = fun y => -((1 - χS y) * ρ y i) := funext (hb i)
      have hρdiff : DifferentiableAt ℝ (fun y => ρ y i) x :=
        ((((q i).smooth ⊤).comp chart.symm.contDiff).differentiable (by simp)) x
      have hdχ := hχS.differentiable (by simp) x
      have hder := (((hasFDerivAt_const (x := x) (c := (1 : ℝ))).sub hdχ.hasFDerivAt).mul hρdiff.hasFDerivAt).neg
      have heq : fderiv ℝ (b (Sum.inr i)) x (basis i) =
          fderiv ℝ χS x (basis i) * ρ x i - (1 - χS x) * fderiv ℝ (fun y => ρ y i) x (basis i) := by
        have hder' := hder.fderiv
        change fderiv ℝ (fun y => -((1 - χS y) * ρ y i)) x = _ at hder'
        rw [hbfun, hder']
        simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.sub_apply]
        ring
      change ‖fderiv ℝ (b (Sum.inr i)) x (basis i)‖ ≤ _
      rw [heq]
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul]
      have hα : ‖fderiv ℝ χS x (basis i)‖ ≤ G := ((fderiv ℝ χS x).le_opNorm (basis i)).trans
        (by simpa only [mul_one] using mul_le_mul (hχgrad x hx) (hbasis i) (norm_nonneg _) hG)
      exact (add_le_add (mul_le_mul hα ((norm_le_pi_norm _ i).trans (hρ x)) (norm_nonneg _) hG)
        (mul_le_mul (hχ' x) (hρder i x) (norm_nonneg _) (by norm_num))).trans
          (le_add_of_nonneg_left (by positivity))
  · intro i
    rcases i with i | i
    · exact (hdir i).trans (le_max_left _ _)
    · exact (hbasis i).trans (le_max_right _ _)

end NavierStokes
