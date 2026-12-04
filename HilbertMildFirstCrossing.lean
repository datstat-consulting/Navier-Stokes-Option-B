import HilbertAdjointCrossing

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- A gap in the absolute endpoint pairings charges the main source or
    one member of the finite residual family. -/
theorem mild_pairing_forcing_or_residual_of_gap {N : ℕ} {gap terminal crossing main : ℝ}
    (hN : 0 < N) (hGap : gap ≤ |terminal| - |crossing|) (residual : Fin N → ℝ)
    (hbalance : terminal - crossing = main + ∑ j, residual j) :
    gap / 2 ≤ |main| ∨ ∃ j, gap / (2 * (N : ℝ)) ≤ |residual j| := by
  have hgap : gap ≤ |main + ∑ j, residual j| := by
    rw [← hbalance]
    exact hGap.trans ((le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _))
  by_cases hmain : gap / 2 ≤ |main|
  · exact Or.inl hmain
  have hsumLarge : gap / 2 ≤ ∑ j, |residual j| := by
    have h := hgap.trans ((abs_add_le _ _).trans
      (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)))
    linarith only [h, lt_of_not_ge hmain]
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |residual j|) hne
  have hbound : (∑ i, |residual i|) ≤ (N : ℝ) * |residual j| := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i hi => hmax i hi)
  refine Or.inr ⟨j, (div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mpr ?_⟩
  linarith only [hsumLarge.trans hbound]

/-- The half-frontier case allocates one quarter of the upper frontier
    to the main source or the finite residual family. -/
theorem mild_pairing_forcing_or_residual {N : ℕ} {frontier terminal crossing main : ℝ}
    (hN : 0 < N) (hhalf : |crossing| = frontier / 2)
    (hhit : frontier ≤ |terminal|) (residual : Fin N → ℝ)
    (hbalance : terminal - crossing = main + ∑ j, residual j) :
    frontier / 4 ≤ |main| ∨ ∃ j, frontier / (4 * (N : ℝ)) ≤ |residual j| := by
  have hGap : frontier / 2 ≤ |terminal| - |crossing| := by
    rw [hhalf]
    linarith only [hhit]
  have h₁ : frontier / 2 / 2 = frontier / 4 := by ring
  have h₂ : frontier / 2 / (2 * (N : ℝ)) = frontier / (4 * (N : ℝ)) := by
    rw [div_div]
    ring
  simpa only [h₁, h₂] using mild_pairing_forcing_or_residual_of_gap hN hGap residual hbalance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 4000000 in
/-- The backward crossing argument needs continuity of the core and the
    mild pairing identity, but no pointwise derivative of the core.
    Main and residual work are scalar pairings against the adjoint test. -/
theorem exists_hilbert_mild_adjoint_first_crossing [CompleteSpace E]
    {a b κ frontier cap : ℝ} {N : ℕ} (hab : a ≤ b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap) (hN : 0 < N)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ)
    (y : ℝ → E) (hy : ContinuousOn y (Icc a b))
    (φ : E) (hφ : ‖φ‖ = 1)
    (hsize : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap) (hhit : frontier ≤ |⟪y b, φ⟫_ℝ|)
    (mainWork : (ℝ → E) → ℝ → ℝ) (residualWork : Fin N → (ℝ → E) → ℝ → ℝ)
    (hbalance : ∀ z : ℝ → E, z b = φ →
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) →
      ∀ q ∈ Ioo a b, ⟪y b, z b⟫_ℝ - ⟪y q, z q⟫_ℝ =
        mainWork z q + ∑ j, residualWork j z q) :
    ∃ z : ℝ → E, z b = φ ∧ (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp (-κ * (b - t))) ∧ (∫ t in a..b, ‖z t‖ ^ 2) ≤ 1 / (2 * κ) ∧
      (frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨ ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧ b - q ≤ Real.log (2 * cap / frontier) / κ ∧
        (frontier / 4 ≤ |mainWork z q| ∨
          ∃ j, frontier / (4 * (N : ℝ)) ≤ |residualWork j z q|)) := by
  obtain ⟨z, hterm, hz, hdecay⟩ := exists_backward_hilbert_adjoint hab hκ.le A hA hcoercive φ
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Icc a b) : ‖z t‖ ≤ Real.exp (-κ * (b - t)) := by
    simpa only [hφ, mul_one] using hdecay t ht
  refine ⟨z, hterm, hz, hd, ?_, ?_⟩
  · simpa only [hφ, one_pow] using integral_sq_norm_annular_adjoint_le hab hκ hzc hdecay
  by_cases hr : frontier / 2 ≤ |⟪y a, z a⟫_ℝ|
  · exact Or.inl hr
  obtain ⟨q, hq, hhalf, hafter, hwindow⟩ := exists_last_annular_adjoint_half_crossing hab hκ hfrontier hcap
    hy hzc hsize hd (lt_of_not_ge hr) (by rwa [hterm])
  refine Or.inr ⟨q, hq, hhalf, hafter, hwindow, ?_⟩
  exact mild_pairing_forcing_or_residual hN hhalf (by rwa [hterm])
    (fun j => residualWork j z q) (hbalance z hterm hz q hq)

set_option maxHeartbeats 4000000 in
/-- The paper's thirteen-component version with explicit integrated
    scalar pairings. The displayed balance is the weak mild identity. -/
theorem exists_hilbert_thirteen_residual_first_crossing [CompleteSpace E]
    {a b κ frontier cap : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ)
    (y : ℝ → E) (hy : ContinuousOn y (Icc a b))
    (φ : E) (hφ : ‖φ‖ = 1)
    (hsize : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap) (hhit : frontier ≤ |⟪y b, φ⟫_ℝ|)
    (main : (ℝ → E) → ℝ → ℝ) (residual : Fin 13 → (ℝ → E) → ℝ → ℝ)
    (hbalance : ∀ z : ℝ → E, z b = φ →
      (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) →
      ∀ q ∈ Ioo a b, ⟪y b, z b⟫_ℝ - ⟪y q, z q⟫_ℝ =
        (∫ t in q..b, main z t) + ∑ j, ∫ t in q..b, residual j z t) :
    ∃ z : ℝ → E, z b = φ ∧ (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp (-κ * (b - t))) ∧ (∫ t in a..b, ‖z t‖ ^ 2) ≤ 1 / (2 * κ) ∧
      (frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨ ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧ b - q ≤ Real.log (2 * cap / frontier) / κ ∧
        (frontier / 4 ≤ |∫ t in q..b, main z t| ∨
          ∃ j, frontier / 52 ≤ |∫ t in q..b, residual j z t|)) := by
  have h := exists_hilbert_mild_adjoint_first_crossing hab hκ hfrontier hcap
    (by decide : 0 < 13) A hA hcoercive y hy φ hφ hsize hhit
    (fun z q => ∫ t in q..b, main z t)
    (fun j z q => ∫ t in q..b, residual j z t) hbalance
  norm_num only [Nat.cast_ofNat, show (4 : ℝ) * 13 = 52 by norm_num] at h
  exact h

end NavierStokes
