import AntiWick

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [MeasurableSpace X] {μ : Measure X}

/-- If a positive anti-Wick mask is one on a measurable collar, its
    squared mask defect is bounded by the phase-space mass outside it. -/
theorem antiWick_maskDefect_le_phaseTail
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {mask : X → ℝ}
    (hmask : Measurable mask) (hbounded : ∀ x, |mask x| ≤ 1)
    (hpos : ∀ x, 0 ≤ mask x) (core : Set X) (hcore : MeasurableSet core)
    (hplateau : ∀ x ∈ core, mask x = 1) (u : H) :
    (∫ x, (1 - mask x) ^ 2 * ‖V u x‖ ^ 2 ∂μ) ≤
      ∫ x in coreᶜ, ‖V u x‖ ^ 2 ∂μ := by
  let F (x : X) := ‖V u x‖ ^ 2
  let W (x : X) := (1 - mask x) ^ 2 * F x
  have hF : Integrable F μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (V u))).mp (Lp.memLp (V u))
  have hle (x : X) : 0 ≤ 1 - mask x ∧ 1 - mask x ≤ 1 :=
    ⟨sub_nonneg.mpr ((le_abs_self _).trans (hbounded x)), sub_le_self _ (hpos x)⟩
  have hW : Integrable W μ := by
    refine hF.mono' (((measurable_const.sub hmask).pow_const 2).aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply mul_le_of_le_one_left (sq_nonneg _)
    simpa only [one_pow] using pow_le_pow_left₀ (hle x).1 (hle x).2 2
  have hzero : (∫ x in core, W x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hcore] with x hx
    simp only [Pi.zero_apply, W, hplateau x hx, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul]
  have htail : (∫ x in coreᶜ, W x ∂μ) ≤ ∫ x in coreᶜ, F x ∂μ := by
    refine setIntegral_mono_on hW.integrableOn hF.integrableOn hcore.compl ?_
    intro x hx
    have hsquare : (1 - mask x) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (hle x).1 (hle x).2 2
    exact mul_le_of_le_one_left (sq_nonneg _) hsquare
  have hsplit := integral_add_compl hcore hW
  rw [hzero, zero_add] at hsplit
  exact hsplit.symm.le.trans htail

end NavierStokes
