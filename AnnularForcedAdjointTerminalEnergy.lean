import AnnularAdjoint

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 4000000 in
/-- A forced adjoint obeys an energy estimate that retains its terminal
    energy, with the coercivity constant explicit. -/
theorem annular_forced_adjoint_energy_with_terminal [CompleteSpace E] {a b κ : ℝ}
    (hab : a ≤ b) (hκ : 0 < κ) (A : ℝ → E →L[ℝ] E) (g z : ℝ → E)
    (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t)
    : ‖z a‖ ^ 2 + κ * (∫ t in a..b, ‖z t‖ ^ 2) ≤
      ‖z b‖ ^ 2 + κ⁻¹ * (∫ t in a..b, ‖g t‖ ^ 2) := by
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hAdj : ContinuousOn (fun t => (A t).adjoint) (Icc a b) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hA
  let deriv (t : ℝ) := 2 * ⟪z t, (A t).adjoint (z t) - g t⟫_ℝ
  let lower (t : ℝ) := κ * ‖z t‖ ^ 2 - κ⁻¹ * ‖g t‖ ^ 2
  have hderiv : ContinuousOn deriv (Icc a b) :=
    (hzc.inner ((hAdj.clm_apply hzc).sub hg)).const_mul 2
  have hlower : ContinuousOn lower (Icc a b) := by
    dsimp only [lower]
    exact ((hzc.norm.pow 2).const_mul κ).sub ((hg.norm.pow 2).const_mul κ⁻¹)
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : lower t ≤ deriv t := by
    have hco := hcoercive t ht (z t)
    have hinner : ⟪z t, (A t).adjoint (z t)⟫_ℝ = ⟪z t, A t (z t)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have hcross : ⟪z t, g t⟫_ℝ ≤ ‖z t‖ * ‖g t‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hyoung : 2 * ‖z t‖ * ‖g t‖ ≤ κ * ‖z t‖ ^ 2 + κ⁻¹ * ‖g t‖ ^ 2 := by
      have hsquare := sq_nonneg (κ * ‖z t‖ - ‖g t‖)
      have hmul : 2 * κ * ‖z t‖ * ‖g t‖ ≤ κ ^ 2 * ‖z t‖ ^ 2 + ‖g t‖ ^ 2 := by nlinarith
      have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hκ.le)
      have hinv : κ⁻¹ * κ = 1 := inv_mul_cancel₀ hκ.ne'
      nlinarith [hdiv, hinv]
    dsimp only [lower, deriv]
    rw [inner_sub_right, hinner]
    linarith
  have hI : (∫ t in a..b, lower t) ≤ ∫ t in a..b, deriv t :=
    intervalIntegral.integral_mono_on hab (hlower.intervalIntegrable_of_Icc hab)
      (hderiv.intervalIntegrable_of_Icc hab) hpoint
  have hF : (∫ t in a..b, deriv t) = ‖z b‖ ^ 2 - ‖z a‖ ^ 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (by simpa only [uIcc_of_le hab] using hzc.norm.pow 2)
    · intro t ht
      rw [min_eq_left hab, max_eq_right hab] at ht
      exact ((hz t ⟨ht.1.le, ht.2.le⟩).norm_sq).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.hasDerivWithinAt
    · exact hderiv.intervalIntegrable_of_Icc hab
  rw [hF] at hI
  have hzint : IntervalIntegrable (fun t => ‖z t‖ ^ 2) volume a b := (hzc.norm.pow 2).intervalIntegrable_of_Icc hab
  have hgint : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume a b := (hg.norm.pow 2).intervalIntegrable_of_Icc hab
  dsimp only [lower] at hI
  rw [intervalIntegral.integral_sub (hzint.const_mul κ) (hgint.const_mul κ⁻¹),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  linarith

end NavierStokes
