import HilbertAdjointTrajectoryStability

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3000000 in
/-- An operator error vanishing uniformly along the limiting adjoint
    trajectory gives uniform convergence of terminal detectors. -/
theorem tendstoUniformlyOn_hilbert_adjoints_of_trajectory_error
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (A : ℝ → E →L[ℝ] E) (B : ℕ → ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc a b)) (hB : ∀ n, ContinuousOn (B n) (Icc a b))
    (hcoercive : ∀ n t, t ∈ Icc a b → ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, B n t x⟫_ℝ)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (z : ℝ → E) (w : ℕ → ℝ → E) (φ : E)
    (hzterm : z b = φ) (hwterm : ∀ n, w n b = φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ n t, t ∈ Icc a b →
      HasDerivWithinAt (w n) ((B n t).adjoint (w n t)) (Icc a b) t)
    (htrajectory : ∀ n t, t ∈ Icc a b → ‖(A t - B n t).adjoint (z t)‖ ≤ δ n) :
    TendstoUniformlyOn w z atTop (Icc a b) := by
  have hlimit : Tendsto (fun n => κ⁻¹ * (δ n ^ 2 * (b - a))) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, mul_zero] using
      ((hδlim.pow 2).mul_const (b - a)).const_mul κ⁻¹
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hevent : ∀ᶠ n in atTop, κ⁻¹ * (δ n ^ 2 * (b - a)) < ε ^ 2 :=
    hlimit.eventually (Iio_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [hevent] with n hn t ht
  have henergy := hilbert_adjoint_trajectory_stability_energy hab hκ (hδ n) A (B n) hA (hB n)
    (hcoercive n) z (w n) φ hzterm (hwterm n) hz (hw n) (htrajectory n) t ht
  have hint : 0 ≤ ∫ r in t..b, ‖w n r - z r‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall ht.2 fun _ => sq_nonneg _
  have hnorm : ‖w n t - z t‖ ^ 2 ≤ κ⁻¹ * (δ n ^ 2 * (b - t)) :=
    (le_add_of_nonneg_right (mul_nonneg hκ.le hint)).trans henergy
  have hwidth : b - t ≤ b - a := sub_le_sub_left ht.1 b
  have hupper : κ⁻¹ * (δ n ^ 2 * (b - t)) ≤ κ⁻¹ * (δ n ^ 2 * (b - a)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwidth (sq_nonneg _)) (inv_nonneg.mpr hκ.le)
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [hnorm.trans hupper, norm_nonneg (w n t - z t)]

end NavierStokes
