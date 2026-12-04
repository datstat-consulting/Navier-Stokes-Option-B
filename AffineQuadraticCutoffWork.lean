import AffineTransportWork

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

private theorem dotVelocity_add_first (u v w : Space) :
    dotVelocity (u + v) w = dotVelocity u w + dotVelocity v w := by
  simp [dotVelocity, add_mul, Finset.sum_add_distrib]

private theorem dotVelocity_add_second (u v w : Space) :
    dotVelocity u (v + w) = dotVelocity u v + dotVelocity u w := by
  simp [dotVelocity, mul_add, Finset.sum_add_distrib]

private theorem dotVelocity_smul_first (a : ℝ) (v w : Space) :
    dotVelocity (a • v) w = a * dotVelocity v w := by
  simp [dotVelocity, Finset.mul_sum, mul_assoc]

private theorem dotVelocity_smul_second (a : ℝ) (v w : Space) :
    dotVelocity v (a • w) = a * dotVelocity v w := by
  simp [dotVelocity, Finset.mul_sum, mul_left_comm]

/-- The difference between quadratic convection cut off before and after
    differentiation contributes this source on the transition of the cutoff. -/
noncomputable def affineQuadraticCutoffCorrection
    (χ : Space → ℝ) (W b : Space → Space) (x : Space) : Space :=
  (χ x ^ 2 - χ x) • fderiv ℝ W x (b x) +
    (2 * χ x * fderiv ℝ χ x (b x)) • W x

set_option maxHeartbeats 1000000 in
/-- In the work of the cutoff correction the derivative falls on the test
    and the cutoff. The underlying velocity enters quadratically. -/
theorem integral_affineQuadraticCutoffCorrection_eq
    {χ : Space → ℝ} {W b Ψ : Space → Space}
    (hχ : ContDiff ℝ 1 χ) (hW : ContDiff ℝ 1 W) (hb : ContDiff ℝ 1 b)
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hdiv : ∀ x, spatialDivergence b x = 0) :
    (∫ x, dotVelocity (Ψ x) (affineQuadraticCutoffCorrection χ W b x)) =
      ∫ x, -(χ x ^ 2 - χ x) * dotVelocity (fderiv ℝ Ψ x (b x)) (W x) +
        fderiv ℝ χ x (b x) * dotVelocity (Ψ x) (W x) := by
  let η (x : Space) := χ x ^ 2 - χ x
  let θ (x : Space) := η x • Ψ x
  let a (x : Space) := 2 * χ x * fderiv ℝ χ x (b x)
  have hη : ContDiff ℝ 1 η := (hχ.pow 2).sub hχ
  have hθ : ContDiff ℝ 1 θ := hη.smul hΨ
  have hθc : HasCompactSupport θ := hΨc.smul_left (f := η)
  have ha : Continuous a :=
    (hχ.continuous.const_mul 2).mul ((hχ.continuous_fderiv one_ne_zero).clm_apply hb.continuous)
  have haψc : HasCompactSupport (fun x => a x • Ψ x) := hΨc.smul_left (f := a)
  have hWb : Continuous (fun x => fderiv ℝ W x (b x)) :=
    (hW.continuous_fderiv one_ne_zero).clm_apply hb.continuous
  have hθb : Continuous (fun x => fderiv ℝ θ x (b x)) :=
    (hθ.continuous_fderiv one_ne_zero).clm_apply hb.continuous
  have hθbc : HasCompactSupport (fun x => fderiv ℝ θ x (b x)) := by
    apply hθc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport θ)
    intro x hx
    by_contra hzero
    apply hx
    change fderiv ℝ θ x (b x) = 0
    rw [fderiv_of_notMem_tsupport ℝ hzero, ContinuousLinearMap.zero_apply]
  have hi := integrable_dotVelocity_of_hasCompactSupport_left hθ.continuous hWb hθc
  have hj := integrable_dotVelocity_of_hasCompactSupport_left hθb hW.continuous hθbc
  have hk := integrable_dotVelocity_of_hasCompactSupport_left (ha.smul hΨ.continuous) hW.continuous haψc
  have hηb (x : Space) : fderiv ℝ η x (b x) = (2 * χ x - 1) * fderiv ℝ χ x (b x) := by
    have hd := hχ.differentiable one_ne_zero x
    change fderiv ℝ (fun y => χ y ^ 2 - χ y) x (b x) = _
    simp only [pow_two]
    change fderiv ℝ (fun y => (χ * χ) y - χ y) x (b x) = _
    rw [fderiv_fun_sub (hd.mul hd) hd]
    change (fderiv ℝ (fun y => χ y * χ y) x - fderiv ℝ χ x) (b x) = _
    rw [fderiv_fun_mul hd hd]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hθderiv (x : Space) :
      fderiv ℝ θ x (b x) = η x • fderiv ℝ Ψ x (b x) + (fderiv ℝ η x (b x)) • Ψ x := by
    change fderiv ℝ (fun y => η y • Ψ y) x (b x) = _
    rw [fderiv_fun_smul (hη.differentiable one_ne_zero x) (hΨ.differentiable one_ne_zero x)]
    rfl
  calc
    _ = ∫ x, dotVelocity (θ x) (fderiv ℝ W x (b x)) + dotVelocity (a x • Ψ x) (W x) := by
      apply integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [affineQuadraticCutoffCorrection, θ, η, a, dotVelocity_add_second,
        dotVelocity_smul_first, dotVelocity_smul_second]
    _ = -(∫ x, dotVelocity (fderiv ℝ θ x (b x)) (W x)) + ∫ x, dotVelocity (a x • Ψ x) (W x) := by
      rw [integral_add hi hk, integral_dotVelocity_transport_eq_neg_of_divergence_zero hW hθ hb hθc hdiv]
    _ = ∫ x, -dotVelocity (fderiv ℝ θ x (b x)) (W x) + dotVelocity (a x • Ψ x) (W x) := by
      change _ = ∫ x, (-(fun y => dotVelocity (fderiv ℝ θ y (b y)) (W y))) x +
        dotVelocity (a x • Ψ x) (W x)
      rw [integral_add hj.neg hk]
      congr 1
      symm
      change (∫ x, -dotVelocity (fderiv ℝ θ x (b x)) (W x)) =
        -(∫ x, dotVelocity (fderiv ℝ θ x (b x)) (W x))
      rw [integral_neg]
    _ = _ := by
      apply integral_congr_ae (Eventually.of_forall fun x => ?_)
      rw [hθderiv, hηb]
      simp only [η, a, dotVelocity_add_first, dotVelocity_smul_first]
      ring

set_option maxHeartbeats 1500000 in
/-- The same transition-region kinetic energy bounds the correction for
    every test with the given bounds on its size and first derivative. -/
theorem abs_integral_affineQuadraticCutoffCorrection_le
    {χ : Space → ℝ} {W b Ψ : Space → Space}
    (hχ : ContDiff ℝ 1 χ) (hW : ContDiff ℝ 1 W) (hb : ContDiff ℝ 1 b)
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (hdiv : ∀ x, spatialDivergence b x = 0)
    {S : Set Space} (hS : MeasurableSet S)
    (hOutside : ∀ x ∉ S, ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ χ =ᶠ[𝓝 x] fun _ => c)
    {C K L L' : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hL' : 0 ≤ L')
    (hχRange : ∀ x ∈ S, χ x ∈ Icc (0 : ℝ) 1)
    (hGrad : ∀ x ∈ S, ‖fderiv ℝ χ x‖ ≤ K)
    (hTest : ∀ x ∈ S, ‖Ψ x‖ ≤ L)
    (hTestGrad : ∀ x ∈ S, ‖fderiv ℝ Ψ x‖ ≤ L')
    (hDrift : ∀ x ∈ S, ‖b x‖ ≤ C * ‖W x‖)
    (hEnergy : IntegrableOn (fun x => ‖W x‖ ^ 2) S) :
    |∫ x, dotVelocity (Ψ x) (affineQuadraticCutoffCorrection χ W b x)| ≤
      3 * C * (L' / 4 + K * L) * ∫ x in S, ‖W x‖ ^ 2 := by
  let f (x : Space) := -(χ x ^ 2 - χ x) * dotVelocity (fderiv ℝ Ψ x (b x)) (W x) +
    fderiv ℝ χ x (b x) * dotVelocity (Ψ x) (W x)
  have hOutsideZero (x : Space) (hx : x ∉ S) : f x = 0 := by
    obtain ⟨c, hc, heq⟩ := hOutside x hx
    have hval := heq.eq_of_nhds
    have hd : fderiv ℝ χ x (b x) = 0 := by
      rw [heq.fderiv_eq, (hasFDerivAt_const (x := x) (c := c)).fderiv, ContinuousLinearMap.zero_apply]
    rcases hc with rfl | rfl <;> simp [f, hval, hd]
  have hf (x : Space) (hx : x ∈ S) :
      ‖f x‖ ≤ 3 * C * (L' / 4 + K * L) * ‖W x‖ ^ 2 := by
    have hm : χ x * (χ x - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hχRange x hx).1 (sub_nonpos.mpr (hχRange x hx).2)
    have hquarter : |-(χ x ^ 2 - χ x)| ≤ 1 / 4 := by
      rw [abs_of_nonneg (by nlinarith only [hm] : 0 ≤ -(χ x ^ 2 - χ x))]
      nlinarith only [sq_nonneg (χ x - 1 / 2)]
    have hχb : |fderiv ℝ χ x (b x)| ≤ K * (C * ‖W x‖) := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ χ x).le_opNorm _).trans
        (mul_le_mul (hGrad x hx) (hDrift x hx) (norm_nonneg _) hK)
    have hΨb : ‖fderiv ℝ Ψ x (b x)‖ ≤ L' * (C * ‖W x‖) :=
      ((fderiv ℝ Ψ x).le_opNorm _).trans
        (mul_le_mul (hTestGrad x hx) (hDrift x hx) (norm_nonneg _) hL')
    have hd : |dotVelocity (fderiv ℝ Ψ x (b x)) (W x)| ≤
        3 * ((L' * (C * ‖W x‖)) * ‖W x‖) :=
      (abs_dotVelocity_le _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hΨb (norm_nonneg _)) (by norm_num))
    have hv : |dotVelocity (Ψ x) (W x)| ≤ 3 * (L * ‖W x‖) :=
      (abs_dotVelocity_le _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hTest x hx) (norm_nonneg _)) (by norm_num))
    rw [Real.norm_eq_abs]
    calc
      |f x| ≤ |-(χ x ^ 2 - χ x)| * |dotVelocity (fderiv ℝ Ψ x (b x)) (W x)| +
          |fderiv ℝ χ x (b x)| * |dotVelocity (Ψ x) (W x)| := by
        rw [← abs_mul (-(χ x ^ 2 - χ x)), ← abs_mul (fderiv ℝ χ x (b x))]
        exact abs_add_le _ _
      _ ≤ (1 / 4) * (3 * ((L' * (C * ‖W x‖)) * ‖W x‖)) +
          (K * (C * ‖W x‖)) * (3 * (L * ‖W x‖)) :=
        add_le_add (mul_le_mul hquarter hd (abs_nonneg _) (by norm_num))
          (mul_le_mul hχb hv (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hbound : ∀ᵐ x ∂volume.restrict S, ‖f x‖ ≤
      3 * C * (L' / 4 + K * L) * ‖W x‖ ^ 2 :=
    (ae_restrict_mem hS).mono fun x hx => hf x hx
  rw [integral_affineQuadraticCutoffCorrection_eq hχ hW hb hΨ hΨc hdiv]
  change |∫ x, f x| ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hOutsideZero, ← integral_const_mul]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le (hEnergy.const_mul (3 * C * (L' / 4 + K * L))) hbound)

#print axioms integral_affineQuadraticCutoffCorrection_eq
#print axioms abs_integral_affineQuadraticCutoffCorrection_le

end NavierStokes
