import AnnularForcedAdjointTerminalEnergy

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 4000000 in
/-- A scalar shift by more than the operator norm makes a bounded
    real Hilbert-space operator coercive. -/
theorem hilbert_shift_coercive (A : E →L[ℝ] E) {M : ℝ}
    (hM : 0 ≤ M) (hA : ‖A‖ ≤ M) (x : E) :
    ‖x‖ ^ 2 ≤ ⟪x, (A + (M + 1) • ContinuousLinearMap.id ℝ E) x⟫_ℝ := by
  have hbound : ‖A x‖ ≤ M * ‖x‖ := A.le_of_opNorm_le hA x
  have hpair := abs_real_inner_le_norm x (A x)
  have hneg := neg_abs_le ⟪x, A x⟫_ℝ
  have hmul := mul_le_mul_of_nonneg_left hbound (norm_nonneg x)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith only [hpair, hneg, hmul]

set_option maxHeartbeats 6000000 in
/-- A forced backward adjoint with a uniformly bounded generator is
    stable under perturbations of both the forcing and terminal value. -/
theorem hilbert_bounded_forced_adjoint_estimate
    {a b M δ : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (A : ℝ → E →L[ℝ] E) (g z : ℝ → E)
    (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hAnorm : ∀ t ∈ Icc a b, ‖A t‖ ≤ M)
    (hgmax : ∀ t ∈ Icc a b, ‖g t‖ ≤ δ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t) :
    ∀ s ∈ Icc a b, ‖z s‖ ≤ Real.exp ((M + 1) * (b - a)) *
      (‖z b‖ + δ * Real.sqrt (b - a)) := by
  let rate := M + 1
  have hrate : 0 ≤ rate := by dsimp only [rate]; linarith
  let weight (t : ℝ) := Real.exp (rate * (t - b))
  let y (t : ℝ) := weight t • z t
  let f (t : ℝ) := weight t • g t
  let A' (t : ℝ) := A t + rate • ContinuousLinearMap.id ℝ E
  have hA' : ContinuousOn A' (Icc a b) := hA.add continuousOn_const
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hw : Continuous weight := by dsimp only [weight]; fun_prop
  have hf : ContinuousOn f (Icc a b) := hw.continuousOn.smul hg
  have hwpos (t : ℝ) : 0 < weight t := Real.exp_pos _
  have hwle (t : ℝ) (ht : t ∈ Icc a b) : weight t ≤ 1 := by
    dsimp only [weight]
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hrate (sub_nonpos.mpr ht.2))
  have hfbound (t : ℝ) (ht : t ∈ Icc a b) : ‖f t‖ ≤ δ := by
    rw [show f t = weight t • g t from rfl, norm_smul, Real.norm_of_nonneg (hwpos t).le]
    exact (mul_le_mul_of_nonneg_left (hgmax t ht) (hwpos t).le).trans
      (mul_le_of_le_one_left hδ (hwle t ht))
  have hco (t : ℝ) (ht : t ∈ Icc a b) (x : E) : (1 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, A' t x⟫_ℝ := by
    simpa only [one_mul, A', rate] using hilbert_shift_coercive (A t) hM (hAnorm t ht) x
  have hy (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt y ((A' t).adjoint (y t) - f t) (Icc a b) t := by
    have hw' : HasDerivWithinAt weight (weight t * rate) (Icc a b) t := by
      simpa only [weight, id_eq, mul_one] using (((hasDerivAt_id t).sub_const b).const_mul rate).exp.hasDerivWithinAt
    have h := hw'.smul (hz t ht)
    refine h.congr_deriv ?_
    simp only [y, f, A', map_add, map_smul, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_sub, mul_smul]
    module
  intro s hs
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  have hsle : s ≤ b := hs.2
  have henergy := annular_forced_adjoint_energy_with_terminal hsle (show (0 : ℝ) < 1 by norm_num)
    A' f y (hA'.mono hsub) (hf.mono hsub) (fun t ht => hco t (hsub ht))
      (fun t ht => (hy t (hsub ht)).mono hsub)
  have hint : (∫ t in s..b, ‖f t‖ ^ 2) ≤ δ ^ 2 * (b - s) := by
    calc
      _ ≤ ∫ _t in s..b, δ ^ 2 := by
        apply intervalIntegral.integral_mono_on hsle
          (((hf.mono hsub).norm.pow 2).intervalIntegrable_of_Icc hsle) intervalIntegrable_const
        intro t ht
        exact pow_le_pow_left₀ (norm_nonneg _) (hfbound t (hsub ht)) 2
      _ = _ := by simp [mul_comm]
  have hyterm : y b = z b := by simp [y, weight]
  have hnonneg : 0 ≤ ∫ t in s..b, ‖y t‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hsle fun _ => sq_nonneg _
  have hybound : ‖y s‖ ^ 2 ≤ ‖z b‖ ^ 2 + δ ^ 2 * (b - s) := by
    rw [hyterm] at henergy
    norm_num only [one_mul, inv_one] at henergy
    linarith only [henergy, hnonneg, hint]
  have hwidth : 0 ≤ b - a := sub_nonneg.mpr hab
  have hwide : b - s ≤ b - a := sub_le_sub_left hs.1 b
  have hroot : (Real.sqrt (b - a)) ^ 2 = b - a := Real.sq_sqrt hwidth
  have hybig : ‖y s‖ ≤ ‖z b‖ + δ * Real.sqrt (b - a) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hwide (sq_nonneg δ)
    have hsq : (δ * Real.sqrt (b - a)) ^ 2 = δ ^ 2 * (b - a) := by rw [mul_pow, hroot]
    have hcross : 0 ≤ ‖z b‖ * (δ * Real.sqrt (b - a)) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg hδ (Real.sqrt_nonneg _))
    nlinarith only [hybound, hmul, hsq, hcross]
  have hinv : ‖z s‖ = Real.exp (rate * (b - s)) * ‖y s‖ := by
    rw [show y s = weight s • z s from rfl, norm_smul, Real.norm_of_nonneg (hwpos s).le]
    have he : rate * (b - s) + rate * (s - b) = 0 := by ring
    rw [show weight s = Real.exp (rate * (s - b)) from rfl, ← mul_assoc, ← Real.exp_add, he,
      Real.exp_zero, one_mul]
  rw [hinv]
  exact (mul_le_mul_of_nonneg_left hybig (Real.exp_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwide hrate)) (by positivity))

end NavierStokes
