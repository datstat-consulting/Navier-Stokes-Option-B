import HilbertLinearEvolution

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A coercive bounded-operator family has a decaying backward adjoint
    evolution on a real Hilbert space. -/
theorem exists_backward_hilbert_adjoint [CompleteSpace E] {a b κ : ℝ}
    (hab : a ≤ b) (hκ : 0 ≤ κ) (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ) (φ : E) :
    ∃ z : ℝ → E, z b = φ ∧ (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp (-κ * (b - t)) * ‖φ‖ := by
  let D (t : ℝ) := -(A (b - t)).adjoint
  have hT : 0 ≤ b - a := sub_nonneg.mpr hab
  have hback : MapsTo (fun t => b - t) (Icc 0 (b - a)) (Icc a b) := by
    intro t ht
    exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hforward : MapsTo (fun t => b - t) (Icc a b) (Icc 0 (b - a)) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩
  have hD : ContinuousOn D (Icc 0 (b - a)) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hA.comp (continuous_const.sub continuous_id).continuousOn hback)).neg
  have hdiss (t : ℝ) (ht : t ∈ Icc 0 (b - a)) (x : E) : ⟪x, D t x⟫_ℝ ≤ -κ * ‖x‖ ^ 2 := by
    change ⟪x, -(A (b - t)).adjoint x⟫_ℝ ≤ _
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm x (A (b - t) x), neg_mul]
    exact neg_le_neg (hcoercive (b - t) (hback ht) x)
  obtain ⟨y, hy₀, hy⟩ := exists_forward_hilbert_linear hT D hD φ
  refine ⟨fun t => y (b - t), by simpa only [sub_self] using hy₀, ?_, ?_⟩
  · intro t ht
    have hclock : HasDerivAt (fun s : ℝ => b - s) (-1) t := by
      simpa using (hasDerivAt_const t b).sub (hasDerivAt_id t)
    have h := (hy (b - t) (hforward ht)).scomp t hclock.hasDerivWithinAt hforward
    simpa only [D, ContinuousLinearMap.neg_apply, neg_one_smul, neg_neg, sub_sub_cancel, Function.comp_apply] using h
  · intro t ht
    simpa only [hy₀] using norm_le_exp_of_hasDerivWithinAt_dissipative hT D hdiss hy (b - t) (hforward ht)

set_option maxHeartbeats 4000000 in
/-- A terminal annular hit in a Hilbert space yields the reset alternative,
    a residual pairing, or the retained forcing pairing on the bounded
    backward half-frontier window. -/
theorem exists_hilbert_adjoint_first_crossing [CompleteSpace E]
    {a b κ frontier cap : ℝ} {N : ℕ} (hab : a ≤ b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap) (hN : 0 < N)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ)
    {y f : ℝ → E} (R : Fin N → ℝ → E) (φ : E) (hφ : ‖φ‖ = 1)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(A t) (y t) + (f t + ∑ j, R j t)) (Icc a b) t)
    (hf : ContinuousOn f (Icc a b)) (hR : ∀ j, ContinuousOn (R j) (Icc a b))
    (hsize : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap) (hhit : frontier ≤ |⟪y b, φ⟫_ℝ|) :
    ∃ z : ℝ → E, z b = φ ∧ (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp (-κ * (b - t))) ∧ (∫ t in a..b, ‖z t‖ ^ 2) ≤ 1 / (2 * κ) ∧
      (frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨ ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧ b - q ≤ Real.log (2 * cap / frontier) / κ ∧
        (frontier / 4 ≤ |∫ t in q..b, ⟪f t, z t⟫_ℝ| ∨
          ∃ j, frontier / (4 * (N : ℝ)) ≤ |∫ t in q..b, ⟪R j t, z t⟫_ℝ|)) := by
  obtain ⟨z, hterm, hz, hdecay⟩ := exists_backward_hilbert_adjoint hab hκ.le A hA hcoercive φ
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Icc a b) : ‖z t‖ ≤ Real.exp (-κ * (b - t)) := by
    simpa only [hφ, mul_one] using hdecay t ht
  refine ⟨z, hterm, hz, hd, ?_, ?_⟩
  · simpa only [hφ, one_pow] using integral_sq_norm_annular_adjoint_le hab hκ hzc hdecay
  by_cases hr : frontier / 2 ≤ |⟪y a, z a⟫_ℝ|
  · exact Or.inl hr
  obtain ⟨q, hq, hhalf, hafter, hwindow⟩ := exists_last_annular_adjoint_half_crossing hab hκ hfrontier hcap
    hyc hzc hsize hd (lt_of_not_ge hr) (by rwa [hterm])
  have hI : Icc q b ⊆ Icc a b := Icc_subset_Icc_left hq.1.le
  refine Or.inr ⟨q, hq, hhalf, hafter, hwindow, annular_adjoint_forcing_or_residual hq.1.le hq.2.le hN A R hy hz
    (((hf.inner hzc).mono hI).intervalIntegrable_of_Icc hq.2.le)
    (fun j => (((hR j).inner hzc).mono hI).intervalIntegrable_of_Icc hq.2.le) hhalf (by rwa [hterm])⟩

end NavierStokes
