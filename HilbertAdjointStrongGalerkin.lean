import HilbertAdjointTrajectoryStability

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3000000 in
/-- Uniform convergence of the operator error on the limiting adjoint
    trajectory gives uniform convergence of the backward detectors. -/
theorem tendstoUniformlyOn_hilbert_adjoints_of_uniform_trajectory_error
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (A : ℝ → E →L[ℝ] E) (B : ℕ → ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc a b)) (hB : ∀ n, ContinuousOn (B n) (Icc a b))
    (hcoercive : ∀ n t, t ∈ Icc a b → ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, B n t x⟫_ℝ)
    (z : ℝ → E) (w : ℕ → ℝ → E) (φ : E)
    (hzterm : z b = φ) (hwterm : ∀ n, w n b = φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ n t, t ∈ Icc a b →
      HasDerivWithinAt (w n) ((B n t).adjoint (w n t)) (Icc a b) t)
    (herror : TendstoUniformlyOn (fun n t => (A t - B n t).adjoint (z t))
      (fun _ => 0) atTop (Icc a b)) :
    TendstoUniformlyOn w z atTop (Icc a b) := by
  let K := κ⁻¹ * (b - a)
  have hK : 0 ≤ K := mul_nonneg (inv_nonneg.mpr hκ.le) (sub_nonneg.mpr hab)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε / (Real.sqrt K + 1)
  have hden : 0 < Real.sqrt K + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hδeq : δ * (Real.sqrt K + 1) = ε := by dsimp only [δ]; field_simp [ne_of_gt hden]
  have hsmall : δ * Real.sqrt K < ε := by nlinarith only [hδeq, hδ]
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp herror δ hδ] with n hn t ht
  have htraj (r : ℝ) (hr : r ∈ Icc a b) : ‖(A r - B n r).adjoint (z r)‖ ≤ δ := by
    have h := hn r hr
    simpa only [dist_eq_norm, zero_sub, norm_neg] using h.le
  have henergy := hilbert_adjoint_trajectory_stability_energy hab hκ hδ.le A (B n) hA (hB n)
    (hcoercive n) z (w n) φ hzterm (hwterm n) hz (hw n) htraj t ht
  have hint : 0 ≤ ∫ r in t..b, ‖w n r - z r‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall ht.2 fun _ => sq_nonneg _
  have hnorm : ‖w n t - z t‖ ^ 2 ≤ κ⁻¹ * (δ ^ 2 * (b - t)) :=
    (le_add_of_nonneg_right (mul_nonneg hκ.le hint)).trans henergy
  have hwidth : b - t ≤ b - a := sub_le_sub_left ht.1 b
  have hupper : κ⁻¹ * (δ ^ 2 * (b - t)) ≤ K * δ ^ 2 := by
    calc
      _ ≤ κ⁻¹ * (δ ^ 2 * (b - a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwidth (sq_nonneg _)) (inv_nonneg.mpr hκ.le)
      _ = _ := by dsimp only [K]; ring
  have hsq : (δ * Real.sqrt K) ^ 2 = K * δ ^ 2 := by rw [mul_pow, Real.sq_sqrt hK]; ring
  have hpoint : ‖w n t - z t‖ ≤ δ * Real.sqrt K :=
    le_of_sq_le_sq (by rw [hsq]; exact hnorm.trans hupper) (mul_nonneg hδ.le (Real.sqrt_nonneg _))
  rw [dist_eq_norm, norm_sub_rev]
  exact hpoint.trans_lt hsmall

end NavierStokes
