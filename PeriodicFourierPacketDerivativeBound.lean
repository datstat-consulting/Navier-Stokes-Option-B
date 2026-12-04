import PeriodicTaylorReceiverPointwise

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

/-- The derivative of a Fourier character has the norm of its phase
    linear map, uniformly in the spatial point. -/
theorem norm_fderiv_modeCharacter_le (k : WaveVector) (x : Space) :
    ‖fderiv ℝ (modeCharacter k) x‖ ≤ ‖modePhase k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hd := (((Complex.hasStrictFDerivAt_exp_real (modePhase k x)).hasFDerivAt).comp x
    (modePhase k).hasFDerivAt).fderiv
  change fderiv ℝ (modeCharacter k) x = _ at hd
  have hv : fderiv ℝ (modeCharacter k) x v = modeCharacter k x * modePhase k v := by
    rw [hd]
    simp [modeCharacter, smul_eq_mul]
  rw [hv, norm_mul, norm_modeCharacter, one_mul]
  exact (modePhase k).le_opNorm v

set_option maxHeartbeats 2500000 in
/-- A coefficient bound controls the full spatial derivative of a finite
    Fourier packet by the sum of the retained phase norms. -/
theorem norm_fderiv_realFourierPacket_le_of_coeff_bound
    (S : Finset WaveVector) (c : WaveVector → ComplexVelocity) {D : ℝ} (hD : 0 ≤ D)
    (hc : ∀ n ∈ S, ∀ i, ‖c n i‖ ≤ D) (x : Space) :
    ‖fderiv ℝ (realFourierPacket S c) x‖ ≤ D * ∑ n ∈ S, ‖modePhase (-n)‖ := by
  have hsum : 0 ≤ ∑ n ∈ S, ‖modePhase (-n)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hD hsum)
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hD hsum) (norm_nonneg _))).mpr
  intro i
  let f (y : Space) := ∑ n ∈ S, c n i * modeCharacter (-n) y
  have hf : ContDiff ℝ ∞ f := ContDiff.sum fun n _ => contDiff_const.mul (smooth_modeCharacter (-n))
  have hproj := ((ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x
    (((smooth_realFourierPacket S c).differentiable (by simp) x).hasFDerivAt)).fderiv
  have hreal := (Complex.reCLM.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
  have hs (n : WaveVector) : DifferentiableAt ℝ (fun y => c n i * modeCharacter (-n) y) x :=
    (contDiff_const.mul (smooth_modeCharacter (-n))).differentiable (by simp) x
  have hcoord : (fderiv ℝ (realFourierPacket S c) x v) i =
      (∑ n ∈ S, c n i * fderiv ℝ (modeCharacter (-n)) x v).re := by
    calc
      _ = fderiv ℝ (fun y => realFourierPacket S c y i) x v := by
        change (fderiv ℝ (realFourierPacket S c) x v) i =
          fderiv ℝ ((ContinuousLinearMap.proj i : Space →L[ℝ] ℝ) ∘ realFourierPacket S c) x v
        rw [hproj]
        rfl
      _ = (fderiv ℝ f x v).re := by
        change fderiv ℝ (Complex.reCLM ∘ f) x v = (fderiv ℝ f x v).re
        rw [hreal]
        rfl
      _ = _ := by
        change (fderiv ℝ (fun y => ∑ n ∈ S, c n i * modeCharacter (-n) y) x v).re = _
        rw [fderiv_fun_sum (fun n _ => hs n)]
        simp only [ContinuousLinearMap.sum_apply]
        congr 1
        apply Finset.sum_congr rfl
        intro n _
        exact congrArg (fun L : Space →L[ℝ] ℂ => L v)
          (fderiv_const_mul ((smooth_modeCharacter (-n)).differentiable (by simp) x) (c n i))
  rw [hcoord, Real.norm_eq_abs]
  calc
    _ ≤ ‖∑ n ∈ S, c n i * fderiv ℝ (modeCharacter (-n)) x v‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ n ∈ S, ‖c n i‖ * ‖fderiv ℝ (modeCharacter (-n)) x v‖ := by
      simpa only [norm_mul] using norm_sum_le (s := S)
        (fun n => c n i * fderiv ℝ (modeCharacter (-n)) x v)
    _ ≤ ∑ n ∈ S, D * (‖modePhase (-n)‖ * ‖v‖) := by
      refine Finset.sum_le_sum fun n hn => ?_
      exact mul_le_mul (hc n hn i)
        (((fderiv ℝ (modeCharacter (-n)) x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_modeCharacter_le (-n) x) (norm_nonneg _)))
        (norm_nonneg _) hD
    _ = (D * ∑ n ∈ S, ‖modePhase (-n)‖) * ‖v‖ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      ring

end NavierStokes
