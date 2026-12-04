import PeriodicAffineHighDerivativeEnergy

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

/-- A compactly supported test whose derivative has a uniform pointwise
    bound has the corresponding finite-volume gradient-energy bound. -/
theorem integral_sq_fderiv_le_support_volume
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (K : Set Space) (hK : IsCompact K) (hKm : MeasurableSet K) (hsupp : tsupport Ψ ⊆ K)
    {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ y, ‖fderiv ℝ Ψ y‖ ≤ D) :
    (∫ y, ‖fderiv ℝ Ψ y‖ ^ 2) ≤ (volume K).toReal * D ^ 2 := by
  let μ : Measure Space := volume.restrict K
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hi : Integrable (fun y => ‖fderiv ℝ Ψ y‖ ^ 2) volume := by
    apply ((hΨ.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
    apply (hc.fderiv ℝ).mono'
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hwhole : (∫ y in K, ‖fderiv ℝ Ψ y‖ ^ 2) = ∫ y, ‖fderiv ℝ Ψ y‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hy (hsupp h))]
      simp)
  rw [← hwhole]
  calc
    _ ≤ ∫ _ : Space, D ^ 2 ∂μ := by
      apply integral_mono_ae hi.integrableOn (integrable_const _)
      exact Eventually.of_forall fun y => pow_le_pow_left₀ (norm_nonneg _) (hbound y) 2
    _ = _ := by
      simp [μ, measureReal_def, Measure.restrict_apply_univ, mul_comm]

end NavierStokes
