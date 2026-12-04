import AnnularAdjoint

open Filter MeasureTheory Set

namespace NavierStokes

/-- A backward exponential decay estimate controls the square budget on
    every subwindow of the adjoint interval. -/
theorem interval_integrable_and_sq_budget_of_backward_decay
    {X : Type*} [NormedAddCommGroup X] {a b s t κ C : ℝ}
    (hab : a ≤ b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hκ : 0 < κ) (hC : 0 ≤ C) (z : ℝ → X) (hz : ContinuousOn z (Icc a b))
    (hdecay : ∀ τ ∈ Icc a b, ‖z τ‖ ≤ C * Real.exp (-κ * (b - τ))) :
    IntervalIntegrable (fun τ => ‖z τ‖ ^ 2) volume s t ∧
      (∫ τ in Ioc s t, ‖z τ‖ ^ 2) ≤ C ^ 2 / (2 * κ) := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hzi : IntervalIntegrable (fun τ => ‖z τ‖ ^ 2) volume s t :=
    ((hz.mono hsub).norm.pow 2).intervalIntegrable_of_Icc hst
  have hdecay' (τ : ℝ) (hτ : τ ∈ Icc a b) :
      ‖(fun q : ℝ => ‖z q‖) τ‖ ≤ Real.exp (-κ * (b - τ)) * ‖C‖ := by
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hC, mul_comm]
    exact hdecay τ hτ
  have hfull := integral_sq_norm_annular_adjoint_le hab hκ (φ := C) hz.norm hdecay'
  have hfull' : (∫ τ in Ioc a b, ‖z τ‖ ^ 2) ≤ C ^ 2 / (2 * κ) := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hC,
      intervalIntegral.integral_of_le hab] using hfull
  have hi : IntegrableOn (fun τ => ‖z τ‖ ^ 2) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp ((hz.norm.pow 2).intervalIntegrable_of_Icc hab)
  have hsubset : Ioc s t ⊆ Ioc a b := fun q hq => ⟨hs.1.trans_lt hq.1, hq.2.trans ht.2⟩
  refine ⟨hzi, ?_⟩
  exact (setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _) (.of_forall hsubset)).trans hfull'

end NavierStokes
