import AnnularForcedAdjointEnergy

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The same local forcing energy bounds every adjoint time slice and
    the integrated adjoint energy. -/
theorem annular_forced_adjoint_uniform_energy [CompleteSpace E] {a b κ : ℝ}
    (hab : a ≤ b) (hκ : 0 < κ) (A : ℝ → E →L[ℝ] E) (g z : ℝ → E)
    (hA : ContinuousOn A (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t)
    (hterminal : z b = 0) :
    (∀ t ∈ Icc a b, ‖z t‖ ^ 2 ≤ κ⁻¹ * ∫ q in a..b, ‖g q‖ ^ 2) ∧
      κ * (∫ q in a..b, ‖z q‖ ^ 2) ≤ κ⁻¹ * (∫ q in a..b, ‖g q‖ ^ 2) := by
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have henergy := annular_forced_adjoint_energy hab hκ A g z hA hg hcoercive hz hterminal
  constructor
  · intro t ht
    have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
    have htenergy := annular_forced_adjoint_energy ht.2 hκ A g z (hA.mono hsub) (hg.mono hsub)
      (fun q hq => hcoercive q (hsub hq)) (fun q hq => (hz q (hsub hq)).mono hsub) hterminal
    have hznonneg : 0 ≤ ∫ q in t..b, ‖z q‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.2 (fun q _ => sq_nonneg ‖z q‖)
    have hgleft : IntervalIntegrable (fun q => ‖g q‖ ^ 2) volume a t :=
      ((hg.norm.pow 2).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hgright : IntervalIntegrable (fun q => ‖g q‖ ^ 2) volume t b :=
      ((hg.norm.pow 2).mono hsub).intervalIntegrable_of_Icc ht.2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hgleft hgright
    have hgleft₀ : 0 ≤ ∫ q in a..t, ‖g q‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 (fun q _ => sq_nonneg ‖g q‖)
    have hcomp : κ⁻¹ * (∫ q in t..b, ‖g q‖ ^ 2) ≤ κ⁻¹ * (∫ q in a..b, ‖g q‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hκ.le)
      linarith
    have hzterm : 0 ≤ κ * (∫ q in t..b, ‖z q‖ ^ 2) := mul_nonneg hκ.le hznonneg
    linarith
  · have hz₀ : 0 ≤ ‖z a‖ ^ 2 := sq_nonneg _
    linarith

end NavierStokes
