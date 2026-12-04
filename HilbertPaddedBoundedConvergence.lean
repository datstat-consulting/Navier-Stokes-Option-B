import HilbertBoundedAdjointConvergence

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 4000000 in
/-- Strongly convergent uniformly bounded projections yield uniformly
    convergent padded Galerkin adjoints for any continuous bounded generator. -/
theorem tendstoUniformlyOn_paddedGalerkin_adjoints_of_bounded_generator
    {a b padding : ℝ} (hab : a ≤ b)
    (Q : ℕ → E →L[ℝ] E) {M : ℝ≥0}
    (hM : ∀ n, ‖Q n‖ ≤ (M : ℝ)) (hQ : ∀ x, Tendsto (fun n => Q n x) atTop (𝓝 x))
    (hQadj : ∀ n, (Q n).adjoint = Q n)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (z : ℝ → E) (w : ℕ → ℝ → E) (φ : E)
    (hzterm : z b = φ) (hwterm : ∀ n, w n b = Q n φ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hw : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (w n)
      ((hilbertPaddedGalerkinOperator (Q n) (A t) padding).adjoint (w n t)) (Icc a b) t) :
    TendstoUniformlyOn w z atTop (Icc a b) := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  have hAnorm (t : ℝ) (ht : t ∈ Icc a b) : ‖A t‖ ≤ C := (hC₀ t ht).trans (le_max_right _ _)
  let D := (M : ℝ) * C * (M : ℝ) + |padding| * (1 + (M : ℝ))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let B (n : ℕ) (t : ℝ) := hilbertPaddedGalerkinOperator (Q n) (A t) padding
  have hB (n : ℕ) : ContinuousOn (B n) (Icc a b) :=
    (continuousOn_const.clm_comp (hA.clm_comp continuousOn_const)).add continuousOn_const
  have hBnorm (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : ‖B n t‖ ≤ D := by
    apply ContinuousLinearMap.opNorm_le_bound _ hD
    intro x
    have hQx : ‖Q n x‖ ≤ (M : ℝ) * ‖x‖ := (Q n).le_of_opNorm_le (hM n) x
    have hAQ : ‖A t (Q n x)‖ ≤ C * ((M : ℝ) * ‖x‖) :=
      ((A t).le_of_opNorm_le (hAnorm t ht) _).trans (mul_le_mul_of_nonneg_left hQx hC)
    have hQAQ : ‖Q n (A t (Q n x))‖ ≤ (M : ℝ) * (C * ((M : ℝ) * ‖x‖)) :=
      ((Q n).le_of_opNorm_le (hM n) _).trans (mul_le_mul_of_nonneg_left hAQ M.2)
    have hdiff : ‖x - Q n x‖ ≤ (1 + (M : ℝ)) * ‖x‖ := by
      calc
        _ ≤ ‖x‖ + ‖Q n x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + (M : ℝ) * ‖x‖ := by linarith only [hQx]
        _ = _ := by ring
    change ‖Q n (A t (Q n x)) + padding • (x - Q n x)‖ ≤ D * ‖x‖
    calc
      _ ≤ ‖Q n (A t (Q n x))‖ + ‖padding • (x - Q n x)‖ := norm_add_le _ _
      _ ≤ (M : ℝ) * (C * ((M : ℝ) * ‖x‖)) + |padding| * ((1 + (M : ℝ)) * ‖x‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hQAQ (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
      _ = D * ‖x‖ := by dsimp only [D]; ring
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have herror := tendstoUniformlyOn_paddedGalerkin_adjoint_error Q hM hQ hQadj A hA padding z hzc
  exact tendstoUniformlyOn_hilbert_adjoints_of_bounded_generators hab hD A B hA hB hBnorm
    z w φ (fun n => Q n φ) hzterm hwterm (hQ φ) hz hw herror

end NavierStokes
