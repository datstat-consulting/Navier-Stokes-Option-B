import HilbertAdjointTrajectoryTerminalStability

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 3000000 in
/-- Uniform trajectory-error convergence and convergence of terminal
    packets give uniform convergence of backward adjoint detectors. -/
theorem tendstoUniformlyOn_hilbert_adjoints_of_trajectory_and_terminal
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (A : ℝ → E →L[ℝ] E) (B : ℕ → ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc a b)) (hB : ∀ n, ContinuousOn (B n) (Icc a b))
    (hcoercive : ∀ n t, t ∈ Icc a b → ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, B n t x⟫_ℝ)
    (z : ℝ → E) (w : ℕ → ℝ → E) (φ : E) (ψ : ℕ → E)
    (hzterm : z b = φ) (hwterm : ∀ n, w n b = ψ n)
    (hψ : Tendsto ψ atTop (𝓝 φ))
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
  let δ := (ε / 2) / (Real.sqrt K + 1)
  have hden : 0 < Real.sqrt K + 1 := by positivity
  have hδ : 0 < δ := div_pos (half_pos hε) hden
  have hδeq : δ * (Real.sqrt K + 1) = ε / 2 := by dsimp only [δ]; field_simp [ne_of_gt hden]
  have hsmall : δ * Real.sqrt K < ε / 2 := by nlinarith only [hδeq, hδ]
  have hterminal : ∀ᶠ n in atTop, ‖ψ n - φ‖ < ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hψ (ε / 2) (half_pos hε)] with n hn
    simpa only [dist_eq_norm, norm_sub_rev] using hn
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp herror δ hδ, hterminal] with n hn hψn t ht
  have htraj (r : ℝ) (hr : r ∈ Icc a b) : ‖(A r - B n r).adjoint (z r)‖ ≤ δ := by
    have h := hn r hr
    simpa only [dist_eq_norm, zero_sub, norm_neg] using h.le
  have henergy := hilbert_adjoint_trajectory_stability_with_terminal hab hκ hδ.le A (B n) hA (hB n)
    (hcoercive n) z (w n) φ (ψ n) hzterm (hwterm n) hz (hw n) htraj t ht
  have hint : 0 ≤ ∫ r in t..b, ‖w n r - z r‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall ht.2 fun _ => sq_nonneg _
  have hnorm : ‖w n t - z t‖ ^ 2 ≤ ‖ψ n - φ‖ ^ 2 + κ⁻¹ * (δ ^ 2 * (b - t)) :=
    (le_add_of_nonneg_right (mul_nonneg hκ.le hint)).trans henergy
  have hwidth : b - t ≤ b - a := sub_le_sub_left ht.1 b
  have hupper : κ⁻¹ * (δ ^ 2 * (b - t)) ≤ K * δ ^ 2 := by
    calc
      _ ≤ κ⁻¹ * (δ ^ 2 * (b - a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwidth (sq_nonneg _)) (inv_nonneg.mpr hκ.le)
      _ = _ := by dsimp only [K]; ring
  have hsq : (δ * Real.sqrt K) ^ 2 = K * δ ^ 2 := by rw [mul_pow, Real.sq_sqrt hK]; ring
  have hterminalSq : ‖ψ n - φ‖ ^ 2 < (ε / 2) ^ 2 := by
    nlinarith [norm_nonneg (ψ n - φ)]
  have herrorSq : (δ * Real.sqrt K) ^ 2 < (ε / 2) ^ 2 := by
    nlinarith [mul_nonneg hδ.le (Real.sqrt_nonneg K)]
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [hnorm, hupper, hsq, hterminalSq, herrorSq, norm_nonneg (w n t - z t)]

end NavierStokes
