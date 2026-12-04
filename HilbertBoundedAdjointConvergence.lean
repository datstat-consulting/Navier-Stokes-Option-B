import HilbertBoundedAdjointStability
import HilbertPaddedGalerkinTerminal

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 5000000 in
/-- Uniform generator bounds, vanishing trajectory error, and convergent
    terminal values imply uniform convergence of the backward adjoints. -/
theorem tendstoUniformlyOn_hilbert_adjoints_of_bounded_generators
    {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (A : ℝ → E →L[ℝ] E) (B : ℕ → ℝ → E →L[ℝ] E)
    (hA : ContinuousOn A (Icc a b)) (hB : ∀ n, ContinuousOn (B n) (Icc a b))
    (hbound : ∀ n t, t ∈ Icc a b → ‖B n t‖ ≤ M)
    (z : ℝ → E) (w : ℕ → ℝ → E) (φ : E) (ψ : ℕ → E)
    (hzterm : z b = φ) (hwterm : ∀ n, w n b = ψ n)
    (hψ : Tendsto ψ atTop (𝓝 φ))
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n) ((B n t).adjoint (w n t)) (Icc a b) t)
    (herror : TendstoUniformlyOn (fun n t => (A t - B n t).adjoint (z t))
      (fun _ => 0) atTop (Icc a b)) :
    TendstoUniformlyOn w z atTop (Icc a b) := by
  let C := Real.exp ((M + 1) * (b - a))
  let L := Real.sqrt (b - a)
  have hC : 0 < C := Real.exp_pos _
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let η := ε / (2 * C * (L + 1))
  have hden : 0 < 2 * C * (L + 1) := by positivity
  have hη : 0 < η := div_pos hε hden
  have hηeq : 2 * C * (L + 1) * η = ε := by dsimp only [η]; field_simp
  have hterm : ∀ᶠ n in atTop, ‖ψ n - φ‖ < η := by
    filter_upwards [Metric.tendsto_nhds.mp hψ η hη] with n hn
    simpa only [dist_eq_norm, norm_sub_rev] using hn
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp herror η hη, hterm] with n hn hψn s hs
  let g (t : ℝ) := (A t - B n t).adjoint (z t)
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hg : ContinuousOn g (Icc a b) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn (hA.sub (hB n))).clm_apply hzc
  have hgmax (t : ℝ) (ht : t ∈ Icc a b) : ‖g t‖ ≤ η := by
    have h := hn t ht
    simpa only [g, dist_eq_norm, zero_sub, norm_neg] using h.le
  have hdiff (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun t => w n t - z t)
        ((B n t).adjoint (w n t - z t) - g t) (Icc a b) t := by
    have h := (hw n t ht).sub (hz t ht)
    refine h.congr_deriv ?_
    dsimp only [g]
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  have hestimate := hilbert_bounded_forced_adjoint_estimate hab hM hη.le (B n) g
    (fun t => w n t - z t) (hB n) hg (hbound n) hgmax hdiff s hs
  change ‖w n s - z s‖ ≤ C * (‖w n b - z b‖ + η * L) at hestimate
  rw [hwterm n, hzterm] at hestimate
  have hsmall : C * (‖ψ n - φ‖ + η * L) < ε := by
    have hsum : ‖ψ n - φ‖ + η * L < η + η * L := by linarith only [hψn]
    have hfirst : C * (‖ψ n - φ‖ + η * L) < C * (η + η * L) :=
      mul_lt_mul_of_pos_left hsum hC
    have heq : C * (η + η * L) = ε / 2 := by
      calc
        _ = (2 * C * (L + 1) * η) / 2 := by ring
        _ = ε / 2 := by rw [hηeq]
    have hsecond : C * (η + η * L) < ε := by rw [heq]; linarith
    exact hfirst.trans hsecond
  simpa only [dist_eq_norm, norm_sub_rev] using hestimate.trans_lt hsmall

end NavierStokes
